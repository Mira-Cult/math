#!/usr/bin/env python3
"""Replay only Calibration's named declarations and their dependencies.
Run the official clean build first.  This is a declaration-level cross-check,
not source elaboration, a statement comparator, or a check of every module.
Requires the official Linux x86-64 4.36.0 release and Python 3.10+.
"""
import argparse
import collections
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import time

ROOTS = """Aperture.Tier.Source.Target.delivered
Aperture.Tier.Source.Target.wellFounded
Aperture.Tier.Native.Ask.Static.gradeLimit
Aperture.Levels.Zero.sameMeasure
Aperture.Calibration.finite
Aperture.Calibration.rooted
Aperture.Levels.Zero.strictGrowth
Aperture.Levels.Omega.prefixSharp
Aperture.Calibration.omegaLimit
Aperture.Graded.Wide.exactLiteral
Aperture.Graded.Wide.escapes
Aperture.PositivePort.Interval.allFiniteRanks
Aperture.PositivePort.Interval.unionRanks
Aperture.PositivePort.Interval.unionCertificates""".splitlines()
ALLOWED = ["propext", "Classical.choice", "Quot.sound"]
MANIFEST = "105fd61eeaa3aecdee8b592605022c85a379cd0556fadb3318527f57a25c829c"
PINS = {
    "lean": "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00",
    "leanexport": "8298d4412a1f8986b5dbfd1d9925211778d8d320fc47b72040c8fdfdd5b603d5",
    "../lib/lean/libInit_shared.so": "eeedc97ceed1a50fbc88d1fbbae0a50e4771b2187aa55730937f82dee9985dcc",
    "../lib/lean/libleanshared.so": "e2c403b411497bbc325d0a26bf57ba0132271750bf6d84e32cd61a9db4777252",
    "../lib/lean/libleanshared_1.so": "9950455d80c620fcacc4e22a4c3490a78020f1880a1fd4f88bc39cf187ec5be8",
    "../lib/lean/libleanshared_2.so": "f98feef07ea4ae2ea88295ae465d6d640a443880d1255a0b25acdf7567ccf060",
    "nanoda_bin": "8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8",
}
META = {
    "exporter": {"name": "lean4export", "version": "3.1.0"},
    "format": {"version": "3.1.0"},
    "lean": {"version": "4.36.0", "githash": "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"},
}

def require(cond, message):
    if not cond:
        raise SystemExit("independent check failed: " + str(message))

def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for data in iter(lambda: f.read(1 << 20), b""):
            h.update(data)
    return h.hexdigest()

def write_json(path, obj):
    path.write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n", encoding="utf-8")

def verify_inputs(core, build, out):
    manifest = core / "sources.sha256"
    require(digest(manifest) == MANIFEST, "different sources.sha256; audit this revision separately")
    modules = []
    for line in manifest.read_text(encoding="utf-8").splitlines():
        m = re.fullmatch(r"([0-9a-f]{64})  src/([A-Za-z0-9_]+)\.lean", line)
        require(m, line)
        sha, module = m.groups()
        require(digest(core / "src" / (module + ".lean")) == sha, module)
        require(digest(build / (module + ".lean")) == sha, "nonmatching build copy: " + module)
        require(not (build / (module + ".olean")).is_symlink(), "linked object: " + module)
        modules.append(module)
    require(len(modules) == len(set(modules)) == 552, "module list")
    declared = (core / "src" / "Calibration.lean").read_text(encoding="utf-8")
    require(re.findall(r"^#print axioms (\S+)$", declared, re.M) == ROOTS, "changed roots")
    require({x.stem for x in (core / "src").glob("*.lean")} == set(modules), "extra source")
    built = {x.stem for x in build.glob("*.olean")}
    require(set(modules) == built, "not the complete dedicated build output directory")
    # Record the actual object files used. The official source build, not
    # hashing these files, is the evidence for how they were produced.
    with (out / "objects.sha256").open("w", encoding="utf-8") as log:
        for m in modules:
            rel = m + ".olean"
            log.write(f"{digest(build / rel)}  {rel}\n")
    (out / "roots.txt").write_text("\n".join(ROOTS) + "\n", encoding="utf-8")

def inventory(path):
    """Independently check root presence and explicit axioms in the export.
    Kernel type checking and validation of the stream are Nanoda's job.
    """
    names = {0: ()}
    wanted = {tuple(x.split(".")): x for x in ROOTS}
    allowed = {tuple(x.split(".")): x for x in ALLOWED}
    found = {}
    axioms = []
    counts = collections.Counter()
    records = 0

    def register(kind, rec):
        name = names[rec["name"]]
        require(not rec.get("isUnsafe", False), "unsafe declaration " + repr(name))
        require(rec.get("safety", "safe") == "safe", "non-safe declaration " + repr(name))
        counts[kind] += 1
        if kind == "axiom":
            require(name in allowed, "unapproved axiom " + repr(name))
            axioms.append(allowed[name])
        if name in wanted:
            root = wanted[name]
            require(kind == "thm" and root not in found, "invalid root " + root)
            found[root] = {"name_id": rec["name"], "type_id": rec["type"],
                           "proof_id": rec["value"]}

    with path.open("rb") as export:
        for records, line in enumerate(export, 1):
            if records == 1:
                require(json.loads(line) == {"meta": META}, "wrong exporter / toolchain")
                continue
            # Only declaration or name records affect this census. The
            # exporter uses sorted JSON keys; reject unfamiliar records.
            if b'"ie":' in line or b'"il":' in line:
                continue
            row = json.loads(line)
            if "in" in row:
                token = row.get("str", row.get("num"))
                component = token.get("str", token.get("i"))
                names[row["in"]] = names[token["pre"]] + (component,)
                continue
            require(len(row) == 1, "bad record " + str(records))
            kind, payload = next(iter(row.items()))
            if kind == "inductive":
                for part in ("types", "ctors", "recs"):
                    for rec in payload[part]:
                        register(part, rec)
            elif kind in ("def", "opaque", "thm", "quot", "axiom"):
                register(kind, payload)
            else:
                require(False, "unexpected record " + str(records))
    require(set(found) == set(ROOTS), "missing theorem(s): " + str(set(ROOTS) - set(found)))
    require(sorted(axioms) == sorted(ALLOWED), "unexpected axiom set " + str(axioms))
    return {"bytes": path.stat().st_size, "sha256": digest(path), "records": records,
            "counts": dict(counts), "declarations": sum(counts.values()),
            "axioms": sorted(axioms), "roots": found, "meta": META}

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--core", type=Path, required=True, help="directory containing sources.sha256")
    ap.add_argument("--build", type=Path, required=True, help="fresh official .olean output directory")
    ap.add_argument("--lean", type=Path, required=True, help="absolute path to official bin/lean")
    ap.add_argument("--out-dir", type=Path, required=True, help="new directory to retain artifacts")
    args = ap.parse_args()
    core = args.core.resolve()
    build = args.build.resolve()
    bin_dir = args.lean.resolve().parent
    out = args.out_dir.resolve()
    require(args.lean.resolve().name == "lean", "specify bin/lean")
    require(not out.exists(), "choose a fresh output directory")
    out.mkdir()
    for name, sha in PINS.items():
        require(digest(bin_dir / name) == sha, "binary mismatch " + name)
    verify_inputs(core, build, out)
    env = {"PATH": str(bin_dir) + os.pathsep + os.defpath, "LEAN_PATH": str(build)}
    result = {"source_manifest": MANIFEST, "tools": PINS, "script": digest(Path(__file__)),
              "objects": digest(out / "objects.sha256"), "calls": []}

    def run(command, output, error, stdin=None):
        print("+", *command, flush=True)
        start = time.monotonic()
        with (out / output).open("wb") as dst, (out / error).open("wb") as err:
            child = subprocess.run([str(bin_dir / command[0]), *command[1:]],
                                   cwd=out, env=env, stdin=stdin or subprocess.DEVNULL,
                                   stdout=dst, stderr=err, check=False)
        result["calls"].append({"command": command, "stdout": output, "stderr": error,
                                "exit": child.returncode, "seconds": round(time.monotonic()-start, 3)})
        write_json(out / "progress.json", result)
        require(child.returncode == 0, f"exit {child.returncode} (read {output} and {error})")

    cfg = {"use_stdin": True, "permitted_axioms": ALLOWED,
           "unpermitted_axiom_hard_error": True, "unsafe_permit_all_axioms": False,
           "nat_extension": True, "string_extension": True,
           "pp_declars": ROOTS, "pp_to_stdout": True, "pp_options": {"proofs": False},
           "print_success_message": True}
    write_json(out / "nanoda.json", cfg)
    result["config"] = digest(out / "nanoda.json")
    run(["lean", "-v"], "lean.log", "lean.err")
    run(["leanexport", "Calibration", "--", *ROOTS], "closure.ndjson", "export.err")
    export = out / "closure.ndjson"
    info = inventory(export)
    result["closure"] = info
    write_json(out / "inventory.json", info)
    print(f"Export: {info['sha256']} / {info['declarations']} declarations", flush=True)
    with export.open("rb") as stream:
        run(["nanoda_bin", "nanoda.json"], "nanoda.log", "nanoda.err", stream)
    recap = (out / "nanoda.log").read_text(encoding="utf-8")
    verdict = f"Checked {info['declarations']} declarations with no errors"
    require(recap.rstrip().endswith(verdict), "missing Nanoda success or count mismatch")
    for root in ROOTS:
        require(re.search(r"^theorem " + re.escape(root) + r"(?:\s|\.{)", recap, re.M),
                "missing theorem readback: " + root)
    require(digest(export) == info["sha256"], "export changed during replay")
    result["nanoda_log"] = digest(out / "nanoda.log")
    result["max_child_rss_KiB"] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    write_json(out / "receipt.json", result)
    print(verdict)
    print(f"{len(ROOTS)} theorem names printed; explicit axioms: {', '.join(info['axioms'])}")

if __name__ == "__main__":
    main()
