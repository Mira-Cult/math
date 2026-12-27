#!/usr/bin/env python3
"""Replay the recovered exact 3,297-module source closure of the original-seed PRA recoder.

This portable source-only driver verifies the historical manifest before any
compilation. It uses the original roots and kernel flags. No git or network
access is required after Lean 4.36.0 is installed.
"""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
MANIFEST_SHA256 = "9a00c49da47bad2ffd21c3d4fc74a033f33ee873e7680ff14c3ed633bf119c4d"
COMPILER = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
TOOLCHAIN = "leanprover/lean4:v4.36.0"
ROOTS = [
    "StockSponsorPRARecodeAudit",
    "StockSponsorPRARecodeFinal",
    "StockSponsorPRARecodeFibre",
    "StockSponsorPRARecodeLocation",
    "StockSponsorPRAUnconditional",
    "StockSponsorPRAMotorTransport",
    "StockSponsorPRAMotorInstruction",
    "StockSponsorLiveWOMotorPrice",
    "StockSponsorLiveWOMotorExact",
    "StockSponsorLiveWOMotorRank",
]
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REJECT = re.compile(r"\b(sorryAx|Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.trustCompiler)\b")


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def load_source():
    src = HERE / "src"
    data = {}
    for path in sorted(src.glob("*.lean")):
        name = path.stem
        if not re.fullmatch(r"[A-Za-z0-9_]+", name):
            raise ValueError(f"unexpected source name {name}")
        data[name] = path.read_bytes()
    manifest = "".join(f"{n} {sha256(data[n])}\n" for n in sorted(data)).encode()
    if len(data) != 3297 or sha256(manifest) != MANIFEST_SHA256:
        raise ValueError("incorrect source closure or historical manifest digest")
    if manifest != (HERE / "sources.sha256").read_bytes():
        raise ValueError("source manifest byte mismatch")
    deps = {}
    for n, body in data.items():
        parents = []
        for line in body.decode().splitlines():
            if not re.match(r"^import\s", line):
                continue
            m = re.fullmatch(r"import ([A-Za-z0-9_.]+) *", line)
            if not m:
                raise ValueError(f"unrecognized import in {n}: {line!r}")
            d = m.group(1)
            if d.split(".")[0] not in {"Lean", "Std", "Init"}:
                if d not in data:
                    raise ValueError(f"missing dependency {d} of {n}")
                parents.append(d)
        deps[n] = parents
    seen = set()
    def walk(n):
        if n not in seen:
            seen.add(n)
            for d in deps[n]:
                walk(d)
    for root in ROOTS:
        walk(root)
    if seen != set(data):
        raise ValueError("source closure contains unexpected modules")
    return data, deps


def check_axioms(name, source, stdout):
    if REJECT.search(stdout):
        raise RuntimeError(f"{name}: forbidden proof dependency in output")
    dumps = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", stdout)
    for dump in dumps:
        extra = {a.strip() for a in dump.split(",") if a.strip()} - STANDARD_AXIOMS
        if extra:
            raise RuntimeError(f"{name}: unexpected axioms {sorted(extra)}")
    reports = len(dumps) + stdout.count("does not depend on any axioms")
    expected = len(re.findall(rb"^#print axioms ", source, re.M))
    if reports != expected:
        raise RuntimeError(f"{name}: saw {reports} of {expected} requested axiom reports")


def replay(folder, plan, deps, jobs, lean):
    env = dict(os.environ, LEAN_PATH=str(folder), ELAN_TOOLCHAIN=TOOLCHAIN)
    got = subprocess.check_output([lean, "--githash"], text=True, cwd=folder, env=env).strip()
    if got != COMPILER:
        raise RuntimeError(f"Expected {COMPILER}, found {got}")
    print(f"Lean {got}", flush=True)
    audit_mods = {n for n in plan if n.startswith("StockSponsorPRA")} | set(ROOTS)
    def build(name):
        (folder / (name + ".lean")).write_bytes(plan[name])
        command = [
            lean, "--trust=0", "-j1", "-s524288", "-DElab.async=false", "-M12000",
            "-DwarningAsError=true", "-o", name + ".olean", name + ".lean",
        ]
        process = subprocess.run(command, cwd=folder, env=env, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if process.returncode:
            raise RuntimeError(f"{name} failed ({process.returncode})\n{process.stdout}")
        if name in audit_mods:
            check_axioms(name, plan[name], process.stdout)
        return process.stdout
    order = TopologicalSorter(deps)
    order.prepare()
    pending, count = {}, 0
    start = time.monotonic()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while order.is_active():
            for name in order.get_ready():
                pending[pool.submit(build, name)] = name
            for done in wait(pending, return_when=FIRST_COMPLETED).done:
                name = pending.pop(done)
                output = done.result()
                count += 1
                print(f"[{count}/{len(plan)}] {name}", flush=True)
                if name in audit_mods and output:
                    print(output, end="", flush=True)
                order.done(name)
    print(f"{count} modules passed in {time.monotonic() - start:.1f} seconds.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list-only", action="store_true",
                        help="Verify exact source bytes and closure only; no Lean run")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--lean", default="lean", help="Lean executable path")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    plan, deps = load_source()
    print(f"{len(plan)} modules, historical source manifest SHA256 {MANIFEST_SHA256}", flush=True)
    if args.list_only:
        print((HERE / "sources.sha256").read_text(), end="")
        return
    executable = str(Path(args.lean).resolve()) if "/" in args.lean else args.lean
    with tempfile.TemporaryDirectory(prefix="original-seed-pra-recoder-") as tmp:
        replay(Path(tmp).resolve(), plan, deps, args.jobs, executable)


if __name__ == "__main__":
    main()
