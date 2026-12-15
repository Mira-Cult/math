"""Rebuild four pinned Lean sources and the local bridge in a clean directory.

Run with lake env python3 optional/replay.py and either --fetch or --source DIR.
DIR is the root of the truth-mines source tree. No upstream build files,
precompiled modules, or scripts are used. The default Lake target is independent.
"""

from argparse import ArgumentParser
import hashlib
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from urllib.request import urlopen

REV = "e649778b2eb45d879d1a6654f5ca518d8cf9a4c3"
URL = f"https://raw.githubusercontent.com/tomato414941/truth-mines/{REV}"
PACKAGE = Path("TruthMines/KrzyzUniformBound")
FILES = {
    "Defs": "604998ffab59218d95712501da508fc19110eac5da4af5b2d0c503a04a9e128d",
    "LogRepresentation": "adf6d5a9c7977c2ea397bbaed7964609ddaf06cac29088d17ad5ce2f28a1f3a5",
    "CaratheodoryToeplitz": "d5c5efc4a63f38b9da282f0d2af293850aaf54a715e5eb910f5f49788173e804",
    "AtomicBoundaryIntegral": "af13689f6a3818d963c3a3a21193398938861389a21e9040c5e9b8c01637cdbd",
}


def source_file(source: Path | None, name: str) -> bytes:
    path = PACKAGE / f"{name}.lean"
    if source is None:
        with urlopen(f"{URL}/{path.as_posix()}", timeout=60) as response:
            data = response.read()
    else:
        data = (source / path).read_bytes()
    if hashlib.sha256(data).hexdigest() != FILES[name]:
        raise SystemExit(f"SHA-256 mismatch for {path} at {REV}")
    return data


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--source", type=Path, help="local truth-mines source root")
    group.add_argument("--fetch", action="store_true", help="download the four .lean files")
    args = parser.parse_args()
    sources = {name: source_file(args.source, name) for name in FILES}
    print(f"Verified {len(sources)} source digests at {REV}", flush=True)
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    lean = [str(Path(prefix) / "bin" / "lean"), "--trust=0"]
    paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    with TemporaryDirectory(prefix="krzyz-") as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *paths]))
        (Path(tmp) / PACKAGE).mkdir(parents=True)
        for name, data in sources.items():
            path = PACKAGE / f"{name}.lean"
            (Path(tmp) / path).write_bytes(data)
            subprocess.run(
                [*lean, "-o", path.with_suffix(".olean"), path], cwd=tmp, env=env, check=True
            )
        bridge = Path(__file__).with_name("Tanaka.lean")
        (Path(tmp) / bridge.name).write_bytes(bridge.read_bytes())
        subprocess.run([*lean, bridge.name], cwd=tmp, env=env, check=True)


if __name__ == "__main__":
    main()
