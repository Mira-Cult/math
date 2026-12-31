#!/usr/bin/env python3
"""Strict fresh replay of the PA reader adapter and its exact old backend.

The old 605-source manifest/archive is verified by its own pinned planner
before selecting the dependency closure. The generic ordinal-analysis
transport package must be built with the same Lean executable.
"""
from argparse import ArgumentParser, Namespace
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, PIPE, STDOUT
import os
import re
import runpy

HERE = Path(__file__).resolve().parent
ROOTS = ("PAStockSource", "PAStockImport", "PAStockReader",
         "PAStockTransport", "PAStockControl")

def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--archive-dir", type=Path, required=True)
    parser.add_argument("--ordinal-path", type=Path, required=True,
                        help="built OrdinalAnalysis Lean module directory")
    parser.add_argument("--lean", required=True)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--plan", action="store_true", help="verify source and count closure without compilation")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    archive_dir = args.archive_dir.resolve()
    plan = runpy.run_path(str(archive_dir / "replay.py"))
    data = plan["sources"](Namespace(archive=archive_dir /
                         "aca-compiler-source.tar.gz", source_dir=None))
    deps = plan["dependency_graph"](data)
    for name in ROOTS:
        data[name] = (HERE / (name + ".lean")).read_bytes()
    for name in ROOTS:
        imports = set()
        for line in data[name].decode().splitlines():
            match = re.match(r"^import\s+(.+)$", line)
            if match:
                for dep in match.group(1).split("--")[0].split():
                    if dep in data:
                        imports.add(dep)
                    elif dep != "OrdinalAnalysis.Transport":
                        raise RuntimeError(f"Unexpected adapter dependency {name}: {dep}")
        deps[name] = imports
    chosen = set()
    def visit(name):
        if name not in chosen:
            chosen.add(name)
            for dep in deps[name]:
                visit(dep)
    for name in ROOTS:
        visit(name)
    print(f"Selected adapter closure: {len(chosen)} total modules", flush=True)
    if args.plan:
        return
    lean = str(Path(args.lean).resolve())
    version = run([lean, "--version"], check=True, capture_output=True,
                  text=True).stdout.strip()
    if "version 4.36.0" not in version or "611c117" not in version:
        raise RuntimeError("Wrong backend toolchain: " + version)
    generic = args.ordinal_path.resolve()
    if not (generic / "OrdinalAnalysis/Transport.olean").is_file():
        raise RuntimeError("Build the generic transport package first")
    print(version, flush=True)
    with TemporaryDirectory(prefix="pa-predicate-reader-") as tmp:
        work = Path(tmp)
        for name in chosen:
            (work / (name + ".lean")).write_bytes(data[name])
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (work, generic))))
        def build(name):
            result = run([lean, "-t0", "-j1", "-DElab.async=false",
                          "-s262144", "-DwarningAsError=true", "-o",
                          name + ".olean", name + ".lean"], cwd=work,
                          env=env, stdout=PIPE, stderr=STDOUT, text=True)
            if result.returncode or "sorryAx" in result.stdout:
                raise RuntimeError(f"{name}: failed\n{result.stdout}")
            if name in ROOTS:
                print(name + "\n" + result.stdout, flush=True)
            return name
        pending, finished, workers = set(chosen), set(), {}
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while pending or workers:
                for name in sorted(pending):
                    if len(workers) >= args.jobs:
                        break
                    if deps[name] <= finished:
                        pending.remove(name)
                        workers[pool.submit(build, name)] = name
                if not workers:
                    raise RuntimeError("dependency cycle")
                ready, _ = wait(workers, return_when=FIRST_COMPLETED)
                for future in ready:
                    workers.pop(future)
                    finished.add(future.result())
                    if len(finished) % 25 == 0:
                        print(f"{len(finished)}/{len(chosen)}", flush=True)
        print(f"strict fresh replay passed: {len(finished)} modules", flush=True)

if __name__ == "__main__":
    main()
