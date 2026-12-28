#!/usr/bin/env python3
"""Verify and replay the source-only ACA / finite induction compiler export.

Default: exact 605-module archive, using the accompanying manifest.
Use --plan to verify full source hashes and the closed import graph without
building any Lean module. Use --source-dir for an already flattened src/
directory instead of the archive. A full build is deliberately opt-in.
"""
from argparse import ArgumentParser
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha1, sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os
import re
import tarfile

HERE = Path(__file__).resolve().parent
ROOTS = (
    "ModeAcaFirstControl", "ModeAcaRecipeCompiler", "ModeAcaExecutable",
    "ModeAcaStockControls", "ModeAcaFinalControl",
)
MANIFEST = HERE / "MANIFEST.tsv"

def git_blob(data):
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def sources(args):
    rows = {}
    for line in MANIFEST.read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        name, gitsha, sh256, path = line.split("\t")
        if (name in rows or not re.fullmatch(r"[A-Za-z0-9_]+", name)
            or path != "src/" + name + ".lean"):
            raise RuntimeError("Invalid or duplicate manifest entry: " + line)
        rows[name] = (gitsha, sh256, path)
    if len(rows) != 605:
        raise RuntimeError("Expected exact 605-module manifest")
    data = {}
    def check(name, content):
        g, s, p = rows[name]
        if git_blob(content) != g or sha256(content).hexdigest() != s:
            raise RuntimeError("Source hash mismatch: " + p)
        data[name] = content
    if args.source_dir:
        for name in rows:
            check(name, (args.source_dir / (name + ".lean")).read_bytes())
    else:
        # Read only the named regular members; do not extract arbitrary paths.
        with tarfile.open(args.archive, "r:gz") as tar:
            members = tar.getmembers()
            expected = {v[2] for v in rows.values()}
            if len(members) != len(expected) or {m.name for m in members} != expected:
                raise RuntimeError("Archive does not contain the exact source members")
            if any(not m.isfile() for m in members):
                raise RuntimeError("Nonregular source archive member")
            for name, (_, _, path) in rows.items():
                f = tar.extractfile(path)
                if f is None:
                    raise RuntimeError("Missing member: " + path)
                check(name, f.read())
    return data

def dependency_graph(data):
    imports = {}
    external = set()
    for name, content in data.items():
        deps = set()
        for line in content.decode().splitlines():
            match = re.match(r"^import\s+(.+)$", line)
            if match:
                for dep in match.group(1).split("--")[0].split():
                    if dep in data:
                        deps.add(dep)
                    elif dep in ("Init", "Std", "Lean") or dep.startswith(("Init.", "Std.", "Lean.")):
                        external.add(dep)
                    else:
                        raise RuntimeError(f"Missing project import {name} -> {dep}")
        imports[name] = deps
    closure = set()
    def visit(name):
        if name not in closure:
            closure.add(name)
            for dep in imports[name]:
                visit(dep)
    for root in ROOTS:
        visit(root)
    if closure != set(data):
        raise RuntimeError("Manifest is not exactly the root closure")
    print(f"{len(closure)} checked project modules; external: {', '.join(sorted(external))}")
    print("Roots: " + ", ".join(ROOTS))
    return imports

def replay(args, data, deps):
    version = run([args.lean, "--version"], check=True, capture_output=True, text=True).stdout
    if "version 4.36.0" not in version or "611c117" not in version:
        raise RuntimeError("Expected the pinned Lean 4.36.0 release: " + version)
    print(version.strip(), flush=True)
    with TemporaryDirectory(prefix="aca-replay-") as scratch:
        work = Path(scratch)
        for name, content in data.items():
            (work / (name + ".lean")).write_bytes(content)
        env = dict(os.environ, LEAN_PATH=str(work))
        def build(name):
            command = [args.lean, "-t0", "-j1", "-DElab.async=false", "-s262144",
                       "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"]
            reply = run(command, cwd=work, env=env, stdout=PIPE, stderr=STDOUT, text=True)
            if reply.returncode or "sorryAx" in reply.stdout:
                raise RuntimeError(f"{name} failed ({reply.returncode})\n{reply.stdout}")
            if name in ROOTS:
                print(name + "\n" + reply.stdout, flush=True)
            return name
        pending, finished, workers = set(data), set(), {}
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while pending or workers:
                for name in sorted(pending):
                    if len(workers) >= args.jobs:
                        break
                    if deps[name] <= finished:
                        pending.remove(name)
                        workers[pool.submit(build, name)] = name
                if not workers:
                    raise RuntimeError("Dependency cycle")
                ready, _ = wait(workers, return_when=FIRST_COMPLETED)
                for future in ready:
                    workers.pop(future)
                    finished.add(future.result())
                    if len(finished) % 25 == 0:
                        print(f"{len(finished)}/{len(data)}", flush=True)
        print(f"Strict clean replay passed: {len(finished)} modules", flush=True)

if __name__ == "__main__":
    from subprocess import PIPE, STDOUT
    p = ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path, default=HERE / "aca-compiler-source.tar.gz")
    p.add_argument("--source-dir", type=Path)
    p.add_argument("--lean", default="lean")
    p.add_argument("--jobs", type=int, default=2)
    p.add_argument("--plan", action="store_true", help="Verify source only")
    p.add_argument("--build", action="store_true", help="Run complete clean Lean replay")
    args = p.parse_args()
    if args.jobs < 1 or args.plan == args.build:
        p.error("choose exactly one of --plan and --build; jobs must be positive")
    data = sources(args)
    deps = dependency_graph(data)
    if args.build:
        replay(args, data, deps)
