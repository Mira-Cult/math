#!/usr/bin/env python3
"""Independent public-packet integrity checks, not a mathematical proof checker."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
FORMAL = ROOT / "formalization"
MARKED_HASH = "1aeafb43c7a9a8f599476ea23bbb5723506d33ca26e5186771fb942a88ad19d7"
COMPANION_HASH = "12fba54d7e9c51ca6e149ae4103a3753378a7cff7cfb3e66bcda19804bfeb880"
TMLIB_REPO = "Mira-Cult/tmlib"
TMLIB_MODULES = {
    f"Shared.Beeping.{leaf}" for leaf in (
        "Events", "Machines", "Refinement", "RefinementEventCount", "RefinementIntervals",
    )
}
REPLACED_BUILD = {
    "formalization/lakefile.toml", "formalization/lake-manifest.json",
    "formalization/scripts/axiom_gate.py",
}
NEW_BUILD = {"formalization/PNP285.lean"}


def require(condition: bool, message: str) -> None:
    if not condition:
        raise SystemExit(message)


def table(path: Path, states: int, marked: bool, digest: str) -> list[tuple]:
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == digest, f"Wrong SHA-256: {path}")
    header = {}
    rows = []
    for line in raw.decode("ascii").splitlines():
        if line.startswith("#! "):
            key, value = line[3:].split(maxsplit=1)
            require(key not in header, f"Duplicate header: {key}")
            header[key] = value
        elif line and not line.startswith("#"):
            fields = line.split()
            require(len(fields) == (6 if marked else 5), "Wrong row width")
            q, read, write, direction, target = fields[:5]
            row = (int(q), int(read), int(write), direction, int(target))
            if marked:
                row += (int(fields[5]),)
            rows.append(row)
    for key, value in {"states": str(states), "start": "0", "blank": "0", "head": "0"}.items():
        require(header.get(key) == value, f"Wrong {key} header")
    require(header.get("format") == ("beeper-events-v1" if marked else "beeper-v1"), "Wrong format")
    if not marked:
        require(header.get("beep") == "1", "Wrong companion observer")
    require(len(rows) == states * 2, "Wrong row count")
    for index, row in enumerate(rows):
        q, read, write, direction, target = row[:5]
        require((q, read) == divmod(index, 2), "Wrong row order or duplicate row")
        require(write in (0, 1) and direction in ("L", "R") and 0 <= target < states,
                "Invalid transition")
        if marked:
            require(row[5] in (0, 1), "Invalid event flag")
    if marked:
        require([r for r in rows if r[5]] == [(121, 1, 0, "L", 1, 1)], "Wrong event mask")
    return rows


def main() -> None:
    marked_rows = table(ROOT / "events.tm", 285, True, MARKED_HASH)
    companion_rows = table(ROOT / "companion.tm", 286, False, COMPANION_HASH)
    quotient = lambda q: 1 if q == 117 else q if q < 117 else q - 1
    for state, read, write, direction, target in companion_rows:
        expected = (quotient(state), read, write, direction, quotient(target), int(target == 1))
        require(marked_rows[2 * quotient(state) + read] == expected,
                f"Wrong event-coloured quotient at companion row {(state, read)}")
    for name in ("events.tm", "companion.tm"):
        require((ROOT / name).read_bytes() == (FORMAL / "Shared/PNP/Record285" / name).read_bytes(),
                f"Display and embedded literal differ: {name}")

    inventory = json.loads((ROOT / "SOURCE-MANIFEST.json").read_text())
    require(inventory["source_revision"] == "d2352cd63de5840d05dcdc89e78dc9f7052ee32f",
            "Unexpected scientific source revision")
    inventory_files = {item["public_path"]: item for item in inventory["files"]}
    require(len(inventory_files) == len(inventory["files"]), "Duplicate inventory path")
    migration = json.loads((ROOT / "TMLIB-MIGRATION.json").read_text())
    require(migration["base_public_revision"] == "3832fda0a92c2595e710b4445cd771074c14a60d",
            "Unexpected pre-migration public revision")
    require(migration["tmlib_repository"] == TMLIB_REPO, "Unexpected TMLib repository")
    modules = migration["migrated_modules"]
    require(set(modules) == TMLIB_MODULES, "Unexpected migrated module names")
    removed = {"formalization/" + name.replace(".", "/") + ".lean" for name in modules}
    require(removed <= inventory_files.keys(), "Replaced modules missing from historical inventory")
    umbrella = migration["removed_public_umbrella"]
    require(umbrella == "formalization/Shared.lean", "Unexpected legacy umbrella")
    for name in removed | {umbrella}:
        path = ROOT / name
        require(not path.exists() and not path.is_symlink(), f"Local TMLib shadow: {path}")
    for key, expected in (("replaced_build_files", REPLACED_BUILD),
                          ("added_build_files", NEW_BUILD)):
        entries = {item["public_path"]: item for item in migration[key]}
        require(set(entries) == expected and len(entries) == len(migration[key]),
                f"Unexpected paths in {key}")
        for name, item in entries.items():
            raw = (ROOT / name).read_bytes()
            require(len(raw) == item["bytes"], f"Wrong migrated length: {name}")
            require(hashlib.sha256(raw).hexdigest() == item["sha256"],
                    f"Wrong migrated digest: {name}")
    require(REPLACED_BUILD <= inventory_files.keys() and not NEW_BUILD & inventory_files.keys(),
            "Migration does not match historical inventory")
    tracked = (inventory_files.keys() - removed) | NEW_BUILD
    for path in FORMAL.rglob("*"):
        if any(part in {".lake", "__pycache__"} for part in path.parts):
            continue
        require(not path.is_symlink(), f"Symlink in formalization: {path}")
        if path.is_file():
            require(str(path.relative_to(ROOT)) in tracked,
                    f"Uninventoried scientific source: {path}")
    unchanged = inventory_files.keys() - removed - REPLACED_BUILD
    for name in unchanged:
        path = ROOT / name
        item = inventory_files[name]
        raw = path.read_bytes()
        require(len(raw) == item["bytes"], f"Wrong length: {path}")
        require(hashlib.sha256(raw).hexdigest() == item["sha256"], f"Wrong digest: {path}")
        blob = hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
        require(blob == item["upstream_git_blob"], f"Wrong upstream Git blob: {path}")

    local_imports = 0
    external_imports = set()
    tmlib_imports = 0
    for path in FORMAL.rglob("*.lean"):
        if ".lake" in path.parts:
            continue
        source = path.read_text()
        for match in re.finditer(r"^\s*(?:public\s+)?import\s+([^\n]+)", source, re.M):
            for name in match[1].split():
                if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", name):
                    continue
                if name in modules:
                    tmlib_imports += 1
                elif name.startswith("Shared."):
                    local_imports += 1
                    target = FORMAL / (name.replace(".", "/") + ".lean")
                    require(target.is_file(), f"Missing local import: {name}")
                else:
                    external_imports.add(name)
        for included in re.findall(r'include_str\s+"([^"]+)"', source):
            require((path.parent / included).is_file(), f"Missing include: {included}")
    manifest = json.loads((FORMAL / "lake-manifest.json").read_text())
    require(len(manifest["packages"]) == 11, "Unexpected lockfile package count")
    require(all(p["url"].startswith("https://github.com/") for p in manifest["packages"]),
            "Non-public dependency URL")
    pins = {p["name"]: p["rev"] for p in manifest["packages"]}
    require(pins["mathlib"] == "0df444a360eaa60ab8c11dca51a86af692955474", "Wrong mathlib pin")
    require(pins["formal_conjectures"] == "5a2fb85045c86e4a184b15ce7531ba199a3c4580", "Wrong complexity pin")
    tmlib_pin = [p for p in manifest["packages"] if p["name"] == "tmlib"]
    require(len(tmlib_pin) == 1 and tmlib_pin[0]["url"] == f"https://github.com/{TMLIB_REPO}.git"
            and pins["tmlib"] == migration["tmlib_revision"]
            and tmlib_pin[0]["inputRev"] == pins["tmlib"], "Wrong TMLib pin")
    tmlib_checkout = FORMAL / ".lake/packages/tmlib"
    for name, item in modules.items():
        require(item["tmlib_path"] == name.replace(".", "/") + ".lean", f"Wrong TMLib path: {name}")
        require(re.fullmatch(r"[0-9a-f]{64}", item["sha256"]) is not None, f"Wrong module digest: {name}")
        if tmlib_checkout.is_dir():
            raw = (tmlib_checkout / item["tmlib_path"]).read_bytes()
            require(hashlib.sha256(raw).hexdigest() == item["sha256"],
                    f"Wrong installed TMLib module digest: {name}")
    require(all(re.fullmatch(r"[0-9a-f]{40}", p["rev"]) for p in manifest["packages"]),
            "Unpinned dependency")
    require((FORMAL / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1",
            "Wrong Lean toolchain")
    print("PASS: 570 marked rows, 572 companion rows, unique event, exact literal copies")
    print("PASS: all 572 event-coloured quotient rows (companion ingress to marked event)")
    print(f"PASS: {len(unchanged)} unchanged upstream source/input files; narrow TMLib migration inventory")
    print(f"PASS: {local_imports} local import edges and literal includes resolve")
    print(f"PASS: {tmlib_imports} import edges point to the five pinned TMLib modules "
          f"({'installed sources checked' if tmlib_checkout.is_dir() else 'not installed'})")
    print(f"External imports: {', '.join(sorted(external_imports))}")
    print("Integrity checks are not kernel checking or mathematical review.")


if __name__ == "__main__":
    main()
