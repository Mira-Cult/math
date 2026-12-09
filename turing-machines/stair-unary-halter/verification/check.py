#!/usr/bin/env python3
"""Cold Lean replay, exact public source verification and literal table check."""

import argparse
from collections import Counter
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha1, sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

PACKAGE = Path(__file__).resolve().parents[1]
EXPECTED = {
    "dependency": 84,
    "native-dependency": 3,
    "proof": 55,
    "native": 2,
    "artifact": 2,
}
GENERATED = ["UnaryBattle" + m for m in ("Return", "Restart", "Cut", "Flights", "Positive")]
VERS = "Lean (version 4.33.1,"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
HEADLINES = {
    "Stair28.UnaryBattleTotal.halts_on_every_unary_input",
    "Stair28.SeededUnaryPA.total_exact",
    "Stair28PublicHalter.arithmetic_totality_true",
    "Stair28ToHardy.TotalToHardy.total_implies_hardy",
    "PAKit.HardyToConPA.hardy_implies_ConPA",
    "Stair28ToConPA.original_stair_unary_total_implies_ConPA",
}
IMPORTS = re.compile(r"^\s*(?:(?:public|private)\s+)?import\s+([^\n]+)", re.M)
MODULE = re.compile(r"[A-Za-z0-9_']+(?:[.][A-Za-z0-9_']+)*")


def exact_documents(repo, source_mode):
    roles = Counter()
    reuse = 0
    sources = {}
    artifacts = {}
    for line in (PACKAGE / "verification/SOURCE.tsv").read_text(encoding="utf-8").splitlines():
        if not line or line.startswith("#"):
            continue
        role, module, scope, source, git_sha, digest = line.split("\t")
        roles[role] += 1
        if scope == "repo":
            reuse += 1
            if source_mode == "public":
                root = repo
            else:
                root = PACKAGE
                source = "lean/deps/sources/" + module
        elif scope == "package":
            root = PACKAGE
        else:
            raise ValueError(f"Unknown source scope: {scope}")
        source_path = (root / source).resolve()
        if not source_path.is_relative_to(root):
            raise ValueError(f"Source path escapes its root: {source}")
        b = source_path.read_bytes()
        got_git = sha1(f"blob {len(b)}\0".encode() + b).hexdigest()
        if sha256(b).hexdigest() != digest or got_git != git_sha:
            raise ValueError(f"Pinned source hash mismatch: {source}")
        if role == "artifact":
            if module != "-" or source in artifacts:
                raise ValueError(f"Invalid artifact row: {source}")
            artifacts[source] = b
        else:
            if not module.endswith(".lean") or not MODULE.fullmatch(module.removesuffix(".lean").replace("/", ".")):
                raise ValueError(f"Invalid module source: {module}")
            if module in sources:
                raise ValueError(f"Duplicate module source: {module}")
            sources[module] = (b, role)
    if roles != EXPECTED or reuse != 42:
        raise ValueError(f"Source manifest has unexpected coverage: {roles!r}; public reuse={reuse}")
    if set(artifacts) != {"machine.tm", "verification/derive.py"}:
        raise ValueError("Expected exactly the literal table and the native proof generator")
    if any(imported.split(".")[0].startswith("Stair28")
           for m, (b, _) in sources.items() if m.startswith("PAKit/")
           for imported in module_imports(b)):
        raise ValueError("Reusable PAKit must not import Stair28 or Stair28ToHardy")
    return sources, artifacts


def module_imports(data):
    return {name for m in IMPORTS.finditer(data.decode("utf-8"))
            for name in m[1].split("--", 1)[0].split() if MODULE.fullmatch(name)}


def cold_build(lean, jobs, strict_deps, staged, sources, artifacts):
    for name, (b, _) in sources.items():
        dst = staged / name
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(b)
    for name, b in artifacts.items():
        dst = staged / name
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(b)
    subprocess.run([os.environ.get("PYTHON", "python3"), "-B", str(staged / "verification/derive.py"),
                    str(staged / "Stair28"), str(staged / "Stair28")], check=True)
    for module in GENERATED:
        name = "Stair28/" + module + ".lean"
        if name in sources:
            raise ValueError(f"Unexpected alias between generated and pinned code: {name}")
        sources[name] = ((staged / name).read_bytes(), "generated-native")

    lean_env = os.environ.copy()
    lean_env["LEAN_PATH"] = str(staged)
    cmd = [lean, "--trust=0", "-j1"]
    mod_of = {m.removesuffix(".lean").replace("/", "."): m for m in sources}
    used = {}
    reverse = {m: [] for m in sources}
    for m, (b, _) in sources.items():
        used[m] = set()
        for imported in module_imports(b):
            if imported in mod_of:
                dep = mod_of[imported]
                used[m].add(dep)
                reverse[dep].append(m)
            elif imported.split(".")[0] not in {"Init", "Lean", "Std"}:
                raise ValueError(f"Unpinned project import: {m} imports {imported}")

    def compile_at(m):
        flags = ["-DwarningAsError=true"] if strict_deps or sources[m][1] == "proof" else []
        return subprocess.run([*cmd, *flags, "-o", m.removesuffix(".lean") + ".olean", m],
                              cwd=staged, env=lean_env, capture_output=True, text=True)

    ready = sorted(m for m, deps in used.items() if not deps)
    count = 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        running = {}
        while ready or running:
            while ready and len(running) < jobs:
                m = ready.pop(0)
                running[pool.submit(compile_at, m)] = m
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in finished:
                m = running.pop(future)
                p = future.result()
                if p.returncode != 0:
                    raise RuntimeError(f"Lean failed ({p.returncode}) on {m}:\n{p.stdout}{p.stderr}")
                count += 1
                print(f"[{count}/{len(sources)}] {m}", flush=True)
                for child in reverse[m]:
                    used[child].remove(m)
                    if not used[child]:
                        ready.append(child)
            ready.sort()
    if count != len(sources):
        raise RuntimeError(f"Dependency cycle; only {count}/{len(sources)} modules built")

    for name in ["Audit.lean", "CheckLiteral.lean"]:
        (staged / name).write_bytes((PACKAGE / "verification" / name).read_bytes())
    audit = subprocess.run([*cmd, "-DwarningAsError=true", "Audit.lean"],
                           cwd=staged, env=lean_env, capture_output=True, text=True)
    print(audit.stdout + audit.stderr, end="")
    audit.check_returncode()
    stated = {}
    line = re.compile(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                      re.M)
    for m in line.finditer(audit.stdout):
        stated[m[1]] = {x.strip() for x in (m[2] or "").split(",") if x.strip()}
    for name in sorted(HEADLINES):
        if name not in stated or (stated[name] - STANDARD_AXIOMS):
            raise RuntimeError(f"Missing or unexpected axiom audit: {name}: {stated.get(name)}")

    subprocess.run([*cmd, "--run", "CheckLiteral.lean", "machine.tm"],
                   cwd=staged, env=lean_env, check=True)
    print("PASS: cold proof replay, audited theorem types/axioms and all-slot literal binding")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo-root", type=Path, default=PACKAGE.parents[1],
                   help="root of the public math checkout; needed files are pinned")
    p.add_argument("--source-mode", choices=("vendor", "public"), default="vendor",
                   help="resolve the 42 public rows from vendored bytes (default) or public checkout")
    p.add_argument("--strict-deps", action="store_true",
                   help="also treat warnings as errors when compiling dependencies and generated sources")
    p.add_argument("--verify-only", action="store_true",
                   help="verify all committed source bytes without running Lean")
    p.add_argument("--jobs", type=int, default=int(os.environ.get("JOBS", "1")),
                   help="parallel Lean processes (default: 1; for memory-bounded systems)")
    args = p.parse_args()
    if args.jobs < 1:
        p.error("--jobs must be positive")
    sources, artifacts = exact_documents(args.repo_root.resolve(), args.source_mode)
    print(f"Verified {len(sources)} Lean sources plus {len(artifacts)} literal/generator inputs",
          flush=True)
    if args.verify_only:
        return
    lean = shutil.which(os.environ.get("LEAN", "lean"))
    if lean is None:
        p.error("Lean 4.33.1 is not on PATH; set LEAN to its executable")
    lean = str(Path(lean).resolve())
    line = subprocess.check_output([lean, "--version"], text=True)
    if not line.startswith(VERS):
        p.error(f"expected Lean 4.33.1; got {line.strip()}")
    with TemporaryDirectory(prefix="stair-unary-cold-") as scratch:
        cold_build(lean, args.jobs, args.strict_deps, Path(scratch), sources, artifacts)


if __name__ == "__main__":
    main()
