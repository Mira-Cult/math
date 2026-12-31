#!/usr/bin/env python3
"""Stage and verify a fresh source closure of the current Laver release.

The original replay manifest and its receipts remain an immutable historical
record. This entry point computes the closure of the same audit roots in the
current factored libraries, including their new native chart modules. It does
not include the opt-in Mathlib interpretation (which has its own Lake package).
"""
import argparse
import hashlib
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LIBS = HERE.parent.parent
IMPORT = re.compile(r"^(?:public |private )?import\s+(?:all\s+)?")
STANDARD = {"Lean", "Std", "Init"}

def dependencies(path):
    return [
        name
        for line in path.read_text().splitlines()
        if IMPORT.match(line)
        for name in IMPORT.sub("", line).split("--")[0].split()
        if name.split(".")[0] not in STANDARD
    ]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workdir", type=Path)
    parser.add_argument("--stage-only", action="store_true")
    args = parser.parse_args()
    work = args.workdir.resolve()
    if work.exists() and any(work.iterdir()):
        raise SystemExit("Replay directory must be empty")
    work.mkdir(parents=True, exist_ok=True)
    prior = json.loads((HERE / "manifest.json").read_text())
    plan = json.loads((HERE / "package-plan.json").read_text())
    roots = sorted(set(prior["roots"]) | {"NativeMarkerClassIso", "MarkerCapabilities"})
    candidates = {}
    for package in plan["packages"]:
        base = LIBS / package["package"]
        for path in base.rglob("*.lean"):
            relative = path.relative_to(base)
            if any(part.startswith(".") for part in relative.parts):
                continue
            name = ".".join(relative.with_suffix("").parts)
            candidates.setdefault(name, []).append((package["package"], path))
    closure = {}
    def visit(name):
        if name in closure:
            return
        choices = candidates.get(name, [])
        assert len(choices) == 1, (name, choices)
        closure[name] = choices[0]
        for dep in dependencies(choices[0][1]):
            visit(dep)
    for root in roots:
        visit(root)
    modules = []
    ownership = {}
    for name, (owner, path) in sorted(closure.items()):
        data = path.read_bytes()
        rel = "src/" + "/".join(name.split(".")) + ".lean"
        dst = work / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(data)
        modules.append({"module": name, "path": rel, "bytes": len(data),
                        "sha256": hashlib.sha256(data).hexdigest()})
        ownership[name] = owner
    manifest = {"toolchain": prior["toolchain"],
                "toolchain_revision": prior["toolchain_revision"],
                "roots": roots, "standard_imports": prior["standard_imports"],
                "modules": modules}
    (work / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    (work / "ownership.json").write_text(json.dumps(ownership, indent=2) + "\n")
    for name in ("build.py", "verify-replay.py"):
        shutil.copyfile(HERE / name, work / name)
    print(f"Staged {len(modules)} exact modules, {len(roots)} audit roots.", flush=True)
    if args.stage_only:
        return
    with (work / "replay.log").open("w") as log:
        subprocess.run([sys.executable, str(work / "build.py")], cwd=work,
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    subprocess.run([sys.executable, str(work / "verify-replay.py")], cwd=work, check=True)

if __name__ == "__main__":
    main()
