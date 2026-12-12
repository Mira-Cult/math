#!/usr/bin/env python3
"""Offline optional PA(P) proof scan. No Git checkout or package download."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
PUBLIC = {
    "PALogic/Spec.lean": (
        "lean/pa-logic/PALogic/Spec.lean",
        "b2eb018e06062fe8a21b4b18d50c909fbb4db0dce7996406df21a55337515460"),
    "Ordinal.lean": (
        "turing-machines/pa-independent-beepers/lean/BeeperPA/Ordinal.lean",
        "06d118c1d4e99f433ae289288d629c6988844b70412c3910ff7fd67c9b9b2c5d"),
}
SOURCE = "PAStage PAExtra PACut PABound PACert PAFence".split()
CLIENTS = ["PAClock", "PAClockCert"]
UNARY = "PALogic.Spec.PA.Unary."
PROBES = {
    "PACert": ["certificate", "allowance", "pricesOf", "boundedOf"],
    "PAFence": ["excludes", "noTI", "noFull"],
    "PABound": ["prices", "bounded", "noDescent"],
    "PAClock": ["onClock", "intoClock", "onAnswers"],
    "PAClockCert": ["guardOf", "clocksOf", "embeddingOf", "noAllBlocks"],
}


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def prepare(args):
    files = {}

    def stage(name, path, expected=None):
        data = path.read_bytes()
        if expected is not None:
            require(hashlib.sha256(data).hexdigest() == expected, f"wrong SHA256: {path}")
        require(name not in files, f"duplicate input: {name}")
        for mod in re.findall(r"^import\s+([\w.]+)", data.decode("utf-8"), re.M):
            dep = mod.replace(".", "/") + ".lean"
            require(mod in ("Init", "Std") or dep in files, f"missing or late import {mod} in {name}")
        files[name] = data

    for name, (rel, digest) in PUBLIC.items():
        stage(name, args.repo / rel, digest)
    for module in SOURCE:
        stage(module + ".lean", HERE / (module + ".lean"))
    if args.target == "clock":
        for row in (HERE / "clock.sha256").read_text(encoding="utf-8").splitlines():
            digest, rel = row.split()
            stage(Path(rel).name, HERE / rel, digest)
        for module in CLIENTS:
            stage(module + ".lean", HERE / (module + ".lean"))
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=("source", "clock"))
    parser.add_argument("--repo", type=Path, default=REPO,
                        help="root containing the two pinned public files")
    parser.add_argument("--plan", action="store_true", help="check inputs, no Lean")
    args = parser.parse_args()
    files = prepare(args)
    print(f"{args.target}: checked {len(files)} inputs", flush=True)
    if args.plan:
        return

    lean = shutil.which(os.getenv("LEAN", "lean"))
    require(lean, "need Lean 4.36.0; set LEAN=/path/to/lean")
    lean = str(Path(lean).absolute())
    version = subprocess.check_output([lean, "--version"], text=True)
    require(re.search(r"version 4\.36\.0(?:,|\s|\))", version), "need 4.36.0; found " + version)
    print(version.strip(), flush=True)
    with tempfile.TemporaryDirectory(prefix="pa-proof-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp, LEAN_NUM_THREADS="1")
        for i, (name, data) in enumerate(files.items(), 1):
            path = Path(tmp) / name
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_bytes(data)
            cmd = [lean, "-j1", "--trust=0", "-DwarningAsError=true"]
            if name == "Ordinal.lean":
                cmd.append("-Dlinter.deprecated=false")
            cmd += ["-o", Path(name).with_suffix(".olean"), name]
            print(f"{i}/{len(files)} {name}", flush=True)
            result = subprocess.run(cmd, cwd=tmp, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True)
            if result.stdout:
                print(result.stdout, end="", flush=True)
            result.check_returncode()
            require("sorryAx" not in result.stdout and "PANIC" not in result.stdout, name)
            for probe in PROBES.get(path.stem, []):
                key = f"'{UNARY}{probe}'"
                if probe == "certificate":
                    line = key + " does not depend on any axioms"
                elif probe in {"allowance", "guardOf"}:
                    line = key + " depends on axioms: [propext]"
                else:
                    line = key + " depends on axioms: [propext, Classical.choice, Quot.sound]"
                require(line in result.stdout, f"check assumptions of {probe}")
        print("PASS", args.target)


if __name__ == "__main__":
    main()
