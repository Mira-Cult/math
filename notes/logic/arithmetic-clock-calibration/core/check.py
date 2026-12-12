#!/usr/bin/env python3
"""Offline source replay. No repository, package cache, or network required."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
BASE = {"Init", "Std", "Lean.Meta.Tactic.Simp.RegisterCommand"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([^\n]+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def sources():
    inputs = {}
    dependencies = {}
    for line in (ROOT / "sources.sha256").read_text().splitlines():
        item = re.fullmatch(r"([0-9a-f]{64})  src/([A-Za-z][A-Za-z0-9_]*)\.lean", line)
        require(item, "Malformed manifest line: " + line)
        digest, name = item.groups()
        path = ROOT / "src" / (name + ".lean")
        require(name not in inputs and path.is_file() and not path.is_symlink(), str(path))
        data = path.read_bytes()
        require(hashlib.sha256(data).hexdigest() == digest, "Changed source: " + name)
        deps = set(re.findall(r"^import\s+(\S+)", data.decode(), re.M)) - BASE
        require(deps <= inputs.keys(), f"{name}: missing or late imports {deps - inputs.keys()}")
        dependencies[name] = deps
        inputs[name] = data
    require(set(inputs) == {p.stem for p in (ROOT / "src").glob("*.lean")}, "Unexpected source list")
    required = {"Calibration"}
    for name in reversed(inputs):
        if name in required:
            required.update(dependencies[name])
    require(required == set(inputs), "Manifest differs from the Calibration import closure")
    print(f"Verified {len(inputs)} source hashes.", flush=True)
    return inputs


def replay(inputs, dest):
    lean = shutil.which(os.environ.get("LEAN_BIN", "lean"))
    require(lean, "Install Lean 4.36.0 or point LEAN_BIN at the executable")
    lean = str(Path(lean).absolute())
    env = dict(os.environ, LEAN_PATH=str(dest), ELAN_TOOLCHAIN="leanprover/lean4:v4.36.0")
    version = subprocess.check_output([lean, "--version"], text=True, env=env, cwd=dest)
    print(version.strip(), flush=True)
    require("version 4.36.0," in version, "Wrong Lean version")
    start = time.monotonic()
    count = 0
    for i, (name, data) in enumerate(inputs.items(), 1):
        (dest / (name + ".lean")).write_bytes(data)
        cmd = [lean, "--trust=0", "-DwarningAsError=true", "-s262144", "-j1",
               "-DElab.async=false", "-o", name + ".olean", name + ".lean"]
        proc = subprocess.run(cmd, text=True, env=env, cwd=dest, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        output = proc.stdout
        if proc.returncode or name == "Calibration":
            print(output, end="", flush=True)
        require(proc.returncode == 0, f"{name}: Lean exited {proc.returncode}")
        expected = re.findall(r"^#print axioms\s+(\S+)", data.decode(), re.M)
        observations = REPORT.findall(output)
        require(len(observations) == len(expected), f"{name}: unexpected probe count\n{output}")
        for request, (decl, axioms) in zip(expected, observations):
            require(decl == request or decl.endswith("." + request), f"{name}: {request} vs {decl}")
            used = {a.strip() for a in axioms.split(",") if a.strip()}
            require(used <= ALLOWED, f"{name}: {decl}: {used - ALLOWED}")
            count += 1
        if i % 10 == 0 or i == len(inputs):
            print(f"{i}/{len(inputs)} {name} ({time.monotonic()-start:.1f}s)", flush=True)
    print(f"Passed: {len(inputs)} modules, {count} ordered axiom probes.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--verify-only", action="store_true", help="only check source hashes and imports")
    p.add_argument("--out-dir", type=Path, help="retain the build in a new directory")
    args = p.parse_args()
    inputs = sources()
    if args.verify_only:
        return
    if args.out_dir:
        dest = args.out_dir.resolve()
        dest.mkdir()
        replay(inputs, dest)
    else:
        with tempfile.TemporaryDirectory(prefix="calibration-") as tmp:
            replay(inputs, Path(tmp).resolve())


if __name__ == "__main__":
    main()
