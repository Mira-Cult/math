#!/usr/bin/env python3
"""Local PA(P) lower proof replay. No network or in-place build."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
MANIFEST = "1cfb1585ec79101b82876baf4594e797fed7ef43509102c817cba9f39e51689e"
AUDIT = "4e17534a4e90cd50dbead7864fa0869398bb9cc4a44e19938d066609c7e4b76e"
PUBLIC = "8d3b2795dc0e51496110c276613fba42e9cfb1ff"


def need(ok, what):
    if not ok:
        raise SystemExit(what)


def sha(s):
    return hashlib.sha256(s).hexdigest()


def load(public):
    manifest = (ROOT / "sources.sha256").read_bytes()
    need(sha(manifest) == MANIFEST, "changed sources.sha256")
    reference = (ROOT / "audit.txt").read_bytes()
    need(sha(reference) == AUDIT, "changed audit.txt")
    inputs = {}
    for row in manifest.decode("utf8").splitlines():
        checksum, name, locator = row.split()
        which, rel = locator.split("/", 1)
        path = {"this": ROOT, "math": public}[which] / rel
        content = path.read_bytes()
        need(checksum == sha(content), f"digest mismatch: {path}")
        need(name not in inputs, f"duplicate module: {name}")
        for module in re.findall(r"^import\s+([\w.]+)", content.decode("utf8"), re.M):
            dep = module.replace(".", "/") + ".lean"
            need(module in {"Init", "Std"} or dep in inputs,
                 f"missing or late dependency {module} in {name}")
        inputs[name] = content
    local = {p.name for p in ROOT.glob("*.lean")}
    need(local == {name for name in inputs if (ROOT / name).is_file()},
         "unexpected local Lean files")
    return inputs, reference


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--math", type=Path, required=True, help="Mira-Cult/math at " + PUBLIC)
    p.add_argument("--plan", action="store_true", help="only check exact bytes and imports")
    args = p.parse_args()
    inputs, reference = load(args.math)
    print(f"Checked {len(inputs)} inputs, {len(reference.splitlines())} expected probes.", flush=True)
    if args.plan:
        return

    lean = shutil.which(os.getenv("LEAN", "lean"))
    need(lean, "need Lean 4.36.0; set LEAN=/path/to/lean")
    lean = str(Path(lean).absolute())
    version = subprocess.check_output([lean, "--version"], text=True)
    need(re.search(r"version 4\.36\.0(?:,|\s|\))", version), "expected Lean 4.36.0: " + version)
    print(version.strip(), flush=True)
    with tempfile.TemporaryDirectory(prefix="pa-vector-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp, LEAN_NUM_THREADS="1")
        for i, (name, content) in enumerate(inputs.items(), 1):
            out = Path(tmp) / name
            out.parent.mkdir(exist_ok=True, parents=True)
            out.write_bytes(content)
            cmd = [lean, "-j1", "-s65536", "--trust=0", "-DElab.async=false", "-DwarningAsError=true"]
            if name in {"Ordinal.lean", "PALogic/PATrace.lean"}:
                cmd.append("-Dlinter.deprecated=false")
            cmd += ["-o", str(Path(name).with_suffix(".olean")), name]
            print(f"{i:2}/{len(inputs)} {name}", flush=True)
            run = subprocess.run(cmd, env=env, cwd=tmp, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT)
            if run.stdout:
                print(run.stdout.decode("utf8"), end="", flush=True)
            run.check_returncode()
            need(b"sorryAx" not in run.stdout and b"PANIC" not in run.stdout, name)
            if name == "PAExecutable.lean":
                need(b"(true, false, true, false)" in run.stdout.splitlines(), "scanner")
            if name == "PAAudit.lean":
                need(run.stdout == reference, "missing, reordered or unexpected axiom reports")
    print("PASS PA vector lower")


if __name__ == "__main__":
    main()
