#!/usr/bin/env python3
"""Summarize the editorial classification of each independent capability."""
from pathlib import Path
from collections import Counter
import json
root = Path(__file__).resolve().parent
ids = json.loads((root / "CAPABILITY_IDS.json").read_text())
rows = [tuple(s.split("\t")) for s in (root / "CAPABILITY_CATEGORIES.tsv").read_text().splitlines() if s]
cats = dict(rows)
assert len(rows) == len(cats) == len(ids)
assert set(cats) == set(ids)
labels = {"mathematical": "Mathematical", "engineering": "Implementation", "protocol": "Protocol"}
assert set(cats.values()) <= set(labels)
domains = list(dict.fromkeys(x.split(".")[0] for x in ids))
counts = Counter(cats.values())
out = [
    "# What the capabilities measure", "",
    "This is an editorial classification for comparing substantially different ordinal analyses, not a theorem that every other field is dispensable. Each ID is still a separately typed contract. Classifications may change as the interface is refined.", "",
    f"Of {len(ids)} contracts: {counts['mathematical']} general mathematical or proof-theoretic goals; {counts['engineering']} reusable implementation and formalization laws; {counts['protocol']} contracts tied to the chosen operational protocol.",
    "", "The mathematical group includes optional research directions such as higher order operators and optimal information strategies, as well as familiar criteria such as weak-base descent and exact calibration. It is not a checklist that every legitimate ordinal analysis must satisfy.",
    "", "Implementation laws are theory-neutral: source and target admission, exact proof checking, codings, and correspondence. These make formalizations reliable without being independent ordinal calculations. Protocol contracts concern replies, freshness, editing, the particular runtime, and resource accounting. A traditional analysis need not use that architecture.",
    "", "| Domain | Mathematical | Implementation | Protocol |", "|---|---:|---:|---:|",
]
for d in domains:
    c = Counter(cats[x] for x in ids if x.startswith(d+"."))
    out.append("| "+d+" | "+" | ".join(str(c[k]) for k in labels)+" |")
out += ["| **Total** | "+" | ".join(str(counts[k]) for k in labels)+" |", "",
        "## Individual classifications", "", "| Capability ID | Category |", "|---|---|"]
for x in ids:
    out.append(f"| {x} | {labels[cats[x]]} |")
out += ["", "See the [complete capability guide](CAPABILITY_GUIDE.md) for the formal definitions and the [matrix](GRANULAR_MATRIX.md) for checked evidence."]
(root / "CAPABILITY_CATEGORIES.md").write_text("\n".join(out)+"\n")
print(dict(counts))
