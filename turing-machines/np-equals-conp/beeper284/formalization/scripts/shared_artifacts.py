#!/usr/bin/env python3
"""Give standalone Lean tools one unambiguous compiled Shared module tree.

Run under lake env after building the modules. The temporary view only
references existing artifacts; it elaborates, recompiles, and writes none.
"""
from contextlib import contextmanager
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def is_lean_artifact(path: Path) -> bool:
    return path.name.endswith(('.olean', '.olean.server', '.olean.private', '.ilean', '.ir', '.ir.sig'))


@contextmanager
def merged_lean_path(lean_path: str):
    roots = [Path(part).resolve() for part in lean_path.split(os.pathsep) if part]
    with tempfile.TemporaryDirectory(prefix="shared-olean-view-") as tmp:
        view = Path(tmp)
        for root in dict.fromkeys(roots):
            artifacts = [p for p in root.glob('Shared.*') if is_lean_artifact(p)]
            artifacts.extend(p for p in (root / 'Shared').rglob('*') if is_lean_artifact(p))
            for source in artifacts:
                if not source.is_file():
                    continue
                target = view / source.relative_to(root)
                if target.is_symlink():
                    if target.resolve() != source.resolve():
                        raise RuntimeError(f"duplicate compiled Shared module artifact: {target.relative_to(view)}")
                    continue
                target.parent.mkdir(parents=True, exist_ok=True)
                target.symlink_to(source)
        yield str(view) + os.pathsep + lean_path


def main() -> int:
    if len(sys.argv) < 2 or not os.environ.get('LEAN_PATH'):
        raise SystemExit("usage: lake env python3 scripts/shared_artifacts.py COMMAND [ARGS ...]")
    with merged_lean_path(os.environ['LEAN_PATH']) as path:
        return subprocess.run(sys.argv[1:], env=dict(os.environ, LEAN_PATH=path)).returncode


if __name__ == '__main__':
    sys.exit(main())
