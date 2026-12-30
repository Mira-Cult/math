#!/usr/bin/env python3
"""Rebuild the selected exact source closure from the installed public libraries."""
import argparse, hashlib, json, shutil, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LIBRARIES = HERE.parent.parent
def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workdir", type=Path, help="Empty output directory for Lean objects and logs")
    work = parser.parse_args().workdir.resolve()
    if work.exists() and any(work.iterdir()):
        raise SystemExit("Replay directory must be empty")
    work.mkdir(parents=True, exist_ok=True)
    subprocess.run([sys.executable, str(HERE / "layout-audit.py")], check=True)
    manifest = json.loads((HERE / "manifest.json").read_text())
    owners = {name: pack["package"] for pack in json.loads((HERE / "package-plan.json").read_text())["packages"] for name in pack["modules"]}
    assert set(owners) == {i["module"] for i in manifest["modules"]}
    for item in manifest["modules"]:
        name = item["module"]
        src = LIBRARIES / owners[name] / Path(*name.split(".")).with_suffix(".lean")
        data = src.read_bytes()
        assert hashlib.sha256(data).hexdigest() == item["sha256"], f"Source mismatch: {src}"
        out = work / item["path"]
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_bytes(data)
    for name in ("manifest.json", "build.py", "verify-replay.py"):
        shutil.copyfile(HERE / name, work / name)
    with (work / "replay.log").open("w") as log:
        subprocess.run([sys.executable, str(work / "build.py")], cwd=work, stdout=log, stderr=subprocess.STDOUT, check=True)
    subprocess.run([sys.executable, str(work / "verify-replay.py")], cwd=work, check=True)

if __name__ == "__main__":
    main()
