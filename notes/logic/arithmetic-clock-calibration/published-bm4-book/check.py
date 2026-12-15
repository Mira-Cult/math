"""Rebuild the exact CommonBook endpoints with the published BMS strict order.

This is a read-only client of an existing git checkout of apgoucher/z2_eq_bm4
and its Lake dependencies. The assembled model and all new objects go in a fresh
temporary directory. See README.md for the pins and the setup command.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
AP = "9bd7bb00bf9f6f191be45704c38b9f019278765c"
TOOLCHAIN = "4.33.0-rc1"
MODEL = "0438483f2c550186d7196f0ff218d14a882787617825697f9a3ef572780e1175"
ADAPTER = ("BookBridge", "BookExport", "PublishedMatrix", "Published",
           "PublishedAudit", "PublishedOrigin")


def require(test, message):
    if not test:
        raise SystemExit(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def assemble():
    """Read UTF-8 parts in manifest order. There are no generated proof lines."""
    pieces, seen = [], set()
    for row in (HERE / "model.sha256").read_text(encoding="utf-8").splitlines():
        expected, name = row.split()
        require(re.fullmatch(r"model/\d\d-[a-z-]+\.lean\.in", name), "Bad part name")
        require(name not in seen, "Duplicate part: " + name)
        seen.add(name)
        data = (HERE / name).read_bytes()
        require(data.endswith(b"\n") and digest(data) == expected, "Changed part: " + name)
        data.decode("utf-8")
        pieces.append(data)
    data = b"".join(pieces)
    require(digest(data) == MODEL, "Model bytes differ: " + digest(data))
    common(data)
    print(f"Model: {len(pieces)} parts, {len(data)} bytes, {MODEL}", flush=True)
    return data


def common(data):
    # Remove the single imported BMS header. RuntimeProjection includes its
    # original three trailing LF separators. Each definition ends at its blank line.
    s = data.split(b"\n", 1)[1]
    for row in (HERE / "interface.txt").read_text().splitlines():
        name, n, sha = row.split()
        if name == "RuntimeProjection":
            block = s[:int(n)]
        else:
            d = {"Runtime.step": "step (rows : List MixedRow)",
                 "ofChecked": "ofChecked (p : Pf)"}.get(name, name + " ")
            i = s.index(b"def " + d.encode())
            block = s[i:s.index(b"\n\n", i)]
        require(len(block) == int(n) and digest(block) == sha,
                "Archive interface changed: " + name)


def git(root, *args):
    return subprocess.check_output(["git", "-C", root, *args], text=True).strip()


def upstream(path):
    require(git(path, "rev-parse", "HEAD") == AP, "Wrong upstream HEAD")
    require(not git(path, "status", "--porcelain", "--untracked-files=no"),
            "Upstream tracked files changed")
    deps = []
    for p in json.loads((path / "lake-manifest.json").read_bytes())["packages"]:
        d = path / ".lake" / "packages" / p["name"]
        require(git(d, "rev-parse", "HEAD") == p["rev"], "Wrong dependency " + p["name"])
        deps.append(d / ".lake" / "build" / "lib" / "lean")
    return sorted(deps)


def closure(up, src, targets):
    seen, ordered = set(), []
    def visit(name):
        if name in seen:
            return
        seen.add(name)
        root = up if name.startswith("Z2BM4.") else src
        rel = Path(name.replace(".", "/") + ".lean")
        f = root / rel
        require(f.is_file(), "Missing input " + str(f))
        for child in re.findall(r"^(?:(?:public|meta) )*import (\w[\w.]*)",
                                f.read_text(encoding="utf-8"), flags=re.M):
            if child.startswith("Z2BM4.") or child in ADAPTER or child == "BookModel":
                visit(child)
        ordered.append((name, root, rel))
    for target in targets:
        visit(target)
    return ordered


def verify(up, lean, data, work, matrix_only, checked):
    src, lib = work / "src", work / "lib"
    src.mkdir()
    lib.mkdir()
    (src / "lean-toolchain").write_bytes((up / "lean-toolchain").read_bytes())
    (src / "BookModel.lean").write_bytes(data)
    for name in ADAPTER:
        shutil.copyfile(HERE / (name + ".lean"), src / (name + ".lean"))
    deps = upstream(up)
    env = dict(os.environ, LEAN_NUM_THREADS="1", TMPDIR=str(work),
               LEAN_PATH=os.pathsep.join(map(str, [lib] + deps)))
    version = subprocess.check_output([lean, "--version"], cwd=up, env=env, text=True)
    require(TOOLCHAIN in version and "62eed1db4d67" in version, version)
    require(subprocess.check_output([lean, "--version"], cwd=src, env=env, text=True) == version,
            "The local client and upstream resolve to different versions of Lean")
    print(version.strip(), flush=True)
    targets = ["PublishedMatrix"]
    if not matrix_only:
        targets.extend(["PublishedAudit", "PublishedOrigin"])
    order = closure(up, src, targets)
    require(len(order) == (27 if matrix_only else 223), "Unexpected import closure")
    for name, root, rel in order:
        if root == up:
            git(up, "ls-files", "--error-unmatch", str(rel))
    if checked:
        # Only these two namespaces come from the explicit trusted cache.
        # Do not add its other entries to LEAN_PATH: every client must rebuild.
        print("INCREMENTAL: trusting prechecked upstream and BookModel objects;",
              "rechecking local clients only.", flush=True)
        for name, root, rel in order:
            if root == up or name == "BookModel":
                obj = rel.with_suffix(".olean")
                require((checked / obj).is_file(), "Missing checked input " + str(obj))
                (lib / obj).parent.mkdir(parents=True, exist_ok=True)
                for ext in [".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"]:
                    side = rel.with_suffix(ext)
                    if (checked / side).is_file():
                        (lib / side).symlink_to(checked / side)
        order = [item for item in order if item[0] in ADAPTER]
    for i, (name, root, rel) in enumerate(order, 1):
        print(f"{i}/{len(order)} {name}", flush=True)
        obj = lib / rel.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        cmd = [lean, "-j1", "-DElab.async=false", "-s262144", "--trust=0",
               "-o", obj, rel]
        start = time.monotonic()
        proc = subprocess.run(cmd, cwd=root, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, encoding="utf-8")
        out = proc.stdout
        if proc.returncode or any(k in out for k in ["sorryAx", "declaration uses 'sorry'",
                                                    "PANIC", "error:"]):
            raise SystemExit(out + f"\n{name} failed (exit {proc.returncode})")
        if name in ADAPTER:
            print(out.rstrip())
        if name in ["Published", "PublishedMatrix"]:
            prefix = "PublishedBook" if name == "Published" else name
            for field in ["source", "book"]:
                require(f"'{prefix}.{field}' depends on axioms: "
                        "[propext, Classical.choice, Quot.sound]" in out, name + " axiom audit")
        if name == "PublishedAudit":
            require(out.count("TRACE PublishedBook.") == 2, "Root audit not run")
        if name == "PublishedOrigin":
            require(out.count("ORIGIN ") == 8, "Origin audit not run")
        print("  %.2fs" % (time.monotonic() - start), flush=True)
    print(("CLIENT ONLY: " if checked else "PASS: ") +
          "exact CommonBook.SourceClaim and CommonBook.BookClaim via " +
          ("Z2BM4.RowReflection.matrixWellOrder" if matrix_only else "Z2BM4.bm4WellOrdered"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, help="Pinned checkout with its Lake cache")
    parser.add_argument("--lean", default=os.environ.get("LEAN_BIN", "lean"),
                        help="Lean 4.33.0-rc1 binary (default: lean in upstream checkout)")
    parser.add_argument("--assemble-only", action="store_true", help="Check the local model source; do not invoke Lean")
    parser.add_argument("--matrix-only", action="store_true", help="Use the smaller public import")
    parser.add_argument("--checked-inputs", type=Path, help="Client-only: trust prechecked "
                        "BookModel and Z2BM4 objects here; not a clean build")
    args = parser.parse_args()
    data = assemble()
    if args.assemble_only:
        return
    if not args.upstream:
        parser.error("--upstream required for Lean")
    lean = str(Path(args.lean).resolve()) if os.sep in args.lean else args.lean
    with tempfile.TemporaryDirectory(prefix="published-bm4-") as path:
        verify(args.upstream.resolve(), lean, data, Path(path), args.matrix_only,
               args.checked_inputs.resolve() if args.checked_inputs else None)


if __name__ == "__main__":
    main()
