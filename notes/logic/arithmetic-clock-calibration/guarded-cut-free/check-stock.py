#!/usr/bin/env python3
"""Standalone reader replay for the exact 54 guarded Stock modules."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import os, re, shutil, subprocess, sys

SOURCE_SHA = "2cb5874af477bc3f3f8b44595d3ff378410a4a0343d06b327c9c97f990241add"
EXPORT_SHA = "3ef5cfd846360b5861563cf2f168520836c97394f92410ccd23c50c7ca5e9ed0"
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
ROOTS = ("RichGentzen.Stock.correct", "RichGentzen.Stock.succeeds")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
RECEIPT_OTHERS = {
    "BINARIES.sha256": "a6e03857b25e0006161f49a1ee87f50ad0d34bbf9c9fc442d99a3fbeef6e8ee6",
    "kernel.py": "92b4be73f8cf2dd44783a29933bb2d371358cde28e5d5f3a662e1eef0d26e1dc",
    "roots.txt": "91ad195bfc20143124c2d1c3d946058f20f6c6079a4f5839f3da235cea40ef66",
}
BIN_NAMES = {"lean", "leanexport", "lean4lean", "nanoda_bin", "con-ron"}
ORDER = "RichSyntax RichRules RichGraft RichPhase RichInternalNames RichInternalData RichInternalBracket RichInternalSubst RichInternalProof RichInternalCut Z3Source RichValues RichTemplates RichGuards RichInterpret ApertureOpenWf RichTranslate RichRespect RichAxioms RichValid RichSound RichReadback RichChecking RichLines RichPrinter RichInternalCheck RichDirectCode RichDirectPole RichDirectEquation RichDirectIdentity RichDirectData RichDirectBracket RichDirectSubst RichDirectProof RichDirectFresh RichDirectRun RichDirectBuild RichDirectNormalizer RichStockRaw RichStockPhase RichStockValues RichStockTemplates RichStockGuards RichStockInterpret RichStockArithmetic RichStockTranslate RichStockRespect RichStockAxioms RichStockValid RichStockDerive RichStockExport RichDirectFixture RichExample RichFixture".split()
SHA_LINE = re.compile(r"([a-f0-9]{64})  ([A-Za-z0-9_.-]+)")
IMP = re.compile(r"(?m)^import ([A-Za-z0-9_. ]+)$")
REPORT = re.compile(
    r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
)

def require(b, why):
    if not b:
        raise RuntimeError(why)

def digest(data):
    return sha256(data).hexdigest()

def parse_manifest(blob, expected, names):
    require(digest(blob) == expected, "manifest SHA-256 mismatch")
    table = {}
    for line in blob.decode("ascii").splitlines():
        m = SHA_LINE.fullmatch(line)
        require(m is not None, "malformed manifest record")
        h, n = m.groups()
        require(n not in table and n in names, "duplicate/unexpected manifest name")
        table[n] = h
    require(set(table) == names, "incomplete filename set")
    return table

def get_sources(src, table):
    payload = {}
    met = {"Init"}
    for mod in ORDER:
        n = mod + ".lean"
        b = (src / n).read_bytes()
        require(digest(b) == table[n], f"{n}: wrong frozen bytes")
        deps = {d for group in IMP.findall(b.decode("utf-8")) for d in group.split()}
        require(deps <= met, f"{n}: unbuilt imports {sorted(deps-met)}")
        payload[n] = b
        met.add(mod)
    return payload

def read_reports(s):
    out = {}
    for name, xs in REPORT.findall(s):
        ax = {a.strip() for a in xs.split(",") if a.strip()}
        require(ax <= ALLOWED, f"{name}: unexpected axioms {sorted(ax-ALLOWED)}")
        out.setdefault(name, []).append(ax)
    return out

def run_logged(args, cwd, env, log):
    p = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    log.write_bytes(p.stdout)
    require(p.returncode == 0, f"{args[0]} failed; see {log}")
    return p.stdout.decode("utf-8")

def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--receipt", type=Path, required=True)
    ap.add_argument("--src", type=Path)
    ap.add_argument("--out", type=Path)
    ap.add_argument("--lean", type=Path)
    ap.add_argument("--bin", type=Path, help="exact historical binaries for --kernels")
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--plan", action="store_true", help="manifest and build order only")
    mode.add_argument("--verify-only", action="store_true", help="source bytes and import order only")
    ap.add_argument("--kernels", action="store_true", help="also replay exact historical export")
    a = ap.parse_args()
    rec = a.receipt.resolve()
    names = {n + ".lean" for n in ORDER}
    require(len(ORDER) == len(names) == 54, "internal order cardinality")
    manifest = parse_manifest((rec / "SOURCE.sha256").read_bytes(), SOURCE_SHA, names)
    if a.plan:
        require(not a.kernels, "--plan cannot run kernels")
        print("Exact 54-file manifest; build order (no files compiled):")
        print("\n".join(ORDER))
        return
    require(a.src is not None, "--src required")
    source = get_sources(a.src.resolve(), manifest)
    print("PASS frozen source bytes and import order: 54")
    if a.verify_only:
        require(not a.kernels, "--verify-only cannot run kernels")
        return
    require(a.out is not None, "--out required (must not exist)")
    if a.kernels:
        require(a.bin is not None, "--kernels requires --bin")
        binpath = a.bin.resolve()
        for n, h in RECEIPT_OTHERS.items():
            require(digest((rec / n).read_bytes()) == h, f"{n}: wrong receipt bytes")
        require(tuple((rec / "roots.txt").read_text().splitlines()) == ROOTS,
                "historical roots mismatch")
        pins = parse_manifest((rec / "BINARIES.sha256").read_bytes(),
                              RECEIPT_OTHERS["BINARIES.sha256"], BIN_NAMES)
        for n, h in pins.items():
            require(digest((binpath / n).read_bytes()) == h, f"{n}: wrong frozen binary")
        lean = str(binpath / "lean")
        if a.lean is not None:
            require(a.lean.resolve() == Path(lean).resolve(),
                    "--kernels uses only the frozen lean")
    else:
        lean = str(a.lean.resolve()) if a.lean else shutil.which("lean")
        require(lean is not None, "Lean 4.36.0 not found; use --verify-only")
    out = a.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    build, logs = out / "build", out / "logs"
    build.mkdir(); logs.mkdir()
    for n, b in source.items():
        (build / n).write_bytes(b)
    env = dict(os.environ, LEAN_PATH=str(build), LEAN_NUM_THREADS="1")
    version = run_logged([lean, "--version"], build, env, logs / "lean.version")
    require("version 4.36.0" in version and LEAN_COMMIT in version,
            "wrong Lean 4.36.0 kernel revision")
    cmd = [lean, "--trust=0", "-j1", "-s262144", "-DElab.async=false", "-DwarningAsError=true"]
    for name in ORDER:
        n = name + ".lean"
        s = run_logged(cmd + ["-o", name + ".olean", n], build, env, logs / (name + ".log"))
        rr = read_reports(s)
        want = len(re.findall(r"(?m)^\s*#print axioms ", source[n].decode("utf-8")))
        require(sum(len(v) for v in rr.values()) == want, f"{n}: unexpected axiom report count")
    for i, root in enumerate(ROOTS, 1):
        p = f"RootProbe{i}.lean"
        (build / p).write_text(f"import RichStockExport\n#check RichGentzen.Stock.run\n#check {root}\n#print axioms {root}\n", encoding="ascii")
        s = run_logged(cmd + [p], build, env, logs / f"root{i}.log")
        rr = read_reports(s)
        require(set(rr) == {root} and len(rr[root]) == 1, f"{root}: absent/duplicate report")
        print(f"PASS {root} {sorted(rr[root][0])}")
    if a.kernels:
        kenv = dict(env, PATH=str(binpath) + os.pathsep + env.get("PATH", ""))
        xp = out / "export"
        xp.mkdir()
        helper = [sys.executable, "-B", str(rec / "kernel.py")]
        run_logged(helper + ["emit"], xp, kenv, logs / "export-emit.log")
        require(digest((xp / "closure.ndjson").read_bytes()) == EXPORT_SHA,
                "historical closure digest mismatch; no kernel replay claimed")
        info = run_logged(helper + ["inspect"], xp, kenv, logs / "export-inspect.log")
        require("2 roots  2181 theorem records" in info, "unexpected export root/theorem totals")
        for name in ("lean4lean", "nanoda_bin", "con-ron"):
            run_logged(helper + [name], xp, kenv, logs / (name + "-driver.log"))
            print(f"PASS {name} (immutable export, check logs)")
    print(f"PASS fresh Lean replay of 54 modules; logs in {logs}")

if __name__ == "__main__":
    try:
        main()
    except (OSError, RuntimeError, UnicodeError) as e:
        raise SystemExit(str(e))
