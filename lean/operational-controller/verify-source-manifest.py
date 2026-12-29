#!/usr/bin/env python3
"""Check exact source identity, the scoped controller import DAG and owner paths."""
import hashlib
import json
import re
from pathlib import Path

root = Path(__file__).resolve().parent
manifest = json.loads((root / "SOURCE-MANIFEST.json").read_text())
owners = manifest["physical_modules"]
external = manifest["canonical_imports"]
used = set()
active = set()

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def visit(n):
    if n in active:
        raise ValueError(f"cycle at {n}")
    if n in used:
        return
    active.add(n)
    row = owners[n]
    f = root / row["canonical_path"]
    assert f.is_file() and sha(f) == row["source_sha256"], f
    imports = re.findall(r"^import\s+(\S+)", f.read_text(), re.M)
    assert imports == row["imports"], f
    for m in imports:
        if m.startswith("OperationalController.Physical."):
            visit(m.rsplit(".", 1)[1])
        else:
            assert m in external, (n, m)
    active.remove(n)
    used.add(n)

visit("AutoTicketLedger")
assert used == set(owners), sorted(set(owners) - used)
for m, row in external.items():
    path = root.parent / row["canonical_path"]
    assert path.is_file() and sha(path) == row["candidate_source_sha256"], (m, path)
    expected = Path(m.replace(".", "/") + ".lean")
    candidates = list(root.parent.glob("*/" + str(expected)))
    assert candidates == [path], (m, candidates)
assert (root / "OperationalController.lean").read_text().strip() == "import OperationalController.Physical.Public"
assert re.findall(r"^import\s+(\S+)", (root / "OperationalController/Physical/Public.lean").read_text(), re.M) == ["OperationalController.Physical.AutoTicketLedger"]
expected = {root / r["canonical_path"] for r in owners.values()}
expected |= {root / "OperationalController.lean", root / "OperationalController/Physical/Public.lean"}
actual = set(root.glob("OperationalController/**/*.lean")) | {root / "OperationalController.lean"}
assert actual == expected, actual ^ expected
print(f"PASS {len(owners)} scoped physical owners, {len(external)} canonical direct imports; exact sources and acyclic graph")
