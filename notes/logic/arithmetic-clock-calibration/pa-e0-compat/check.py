#!/usr/bin/env python3
"""Offline replay. Public Ordinal.lean is an input only to this optional package."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
E0 = "06d118c1d4e99f433ae289288d629c6988844b70412c3910ff7fd67c9b9b2c5d"
PUBLIC = "Ordinal.lean"
IN_TREE = HERE / "../../../../turing-machines/pa-independent-beepers/lean/BeeperPA/Ordinal.lean"
PROBES = {
    "ArrowLiteral": ["Pure.lower"],
    "Anchor": ["Pure.Anchor.concrete", "Pure.Anchor.concreteBelow"],
    "Canonical": ["Canonical.lower", "Canonical.four", "Canonical.standard", "Canonical.stops"],
    "GoodsteinClock": ["Pure.Anchor.worked", "Pure.Anchor.paidRun"],
}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("target", choices=("goodstein", "clock", "both"))
    p.add_argument("ordinal", type=Path, nargs="?", default=IN_TREE,
                   help="override the in-tree public source with identical pinned bytes")
    p.add_argument("--plan", action="store_true", help="check sources/import order only; no Lean")
    args = p.parse_args()
    files = {}

    def stage(path, expected=None, name=None):
        name = name or path.name
        data = path.read_bytes()
        if expected is not None and hashlib.sha256(data).hexdigest() != expected:
            raise SystemExit(f"wrong SHA256: {path}")
        if name in files:
            raise SystemExit(f"duplicate: {name}")
        for dep in re.findall(r"^import\s+(\w+)", data.decode("utf-8"), re.M):
            if dep not in ("Init", "Std") and dep + ".lean" not in files:
                raise SystemExit(f"missing or late import {dep} in {name}")
        files[name] = data

    stage(args.ordinal, E0, PUBLIC)
    if args.target != "goodstein":
        for line in (HERE / "imports.sha256").read_text().splitlines():
            digest, rel = line.split()
            stage(HERE / rel, digest)
        stage(HERE / "ArrowLiteral.lean")
        stage(HERE / "Anchor.lean")
    if args.target != "clock":
        stage(HERE / "Canonical.lean")
    if args.target == "both":
        stage(HERE / "GoodsteinClock.lean")
    print(f"{args.target}: checked {len(files)} inputs", flush=True)
    if args.plan:
        return
    lean = shutil.which(os.getenv("LEAN", "lean"))
    if not lean:
        raise SystemExit("need Lean 4.36.0; set LEAN=/path/to/lean")
    lean = str(Path(lean).absolute())
    version = subprocess.check_output([lean, "--version"], text=True)
    if not re.search(r"version 4\.36\.0(?:,|\s|\))", version):
        raise SystemExit(f"need 4.36.0; found {version.strip()}")
    with tempfile.TemporaryDirectory(prefix="pa-e0-") as tmp:
        env = {**os.environ, "LEAN_PATH": tmp}
        for name, data in files.items():
            (Path(tmp) / name).write_bytes(data)
            module = Path(name).stem
            cmd = [lean, "-j1", "--trust=0", "-DwarningAsError=true"]
            if name == PUBLIC:
                cmd += ["-Dlinter.deprecated=false"]
            cmd += ["-o", module + ".olean", name]
            print(f"checking {name}", flush=True)
            result = subprocess.run(cmd, cwd=tmp, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True)
            if result.returncode or module in PROBES:
                print(result.stdout, end="", flush=True)
            result.check_returncode()
            for probe in PROBES.get(module, []):
                prefix = f"'Aperture.Arrow.{probe}' depends on axioms: "
                if prefix + "[propext, Classical.choice, Quot.sound]" not in result.stdout:
                    raise SystemExit(f"check assumptions of {probe}")
        print("PASS", args.target)


if __name__ == "__main__":
    main()
