#!/usr/bin/env python3
"""Summarize the editorial classification of each independent capability."""
from pathlib import Path
from collections import Counter
import argparse
import json
root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--check", action="store_true", help="verify generated views without editing")
args = parser.parse_args()

def emit(name, content):
    path = root / name
    if args.check:
        if not path.exists() or path.read_text() != content:
            raise SystemExit(f"stale generated file: {name}")
    else:
        path.write_text(content)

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
emit("CAPABILITY_CATEGORIES.md", "\n".join(out)+"\n")
matrix = (root / "GRANULAR_MATRIX.md").read_text().split("## Cross-cutting reading-strategy evidence", 1)[0]
primary = ["# Mathematical capabilities across ordinal analyses", "",
           f"This view shows the {counts['mathematical']} contracts classified as general mathematical or proof-theoretic goals. The [full matrix](GRANULAR_MATRIX.md) also records implementation and protocol laws. The [classification](CAPABILITY_CATEGORIES.md) is editorial, not a necessary-and-sufficient definition.", "",
           "[✓](GRANULAR_MATRIX.md#scopes-and-parameters) = exact Lean witness; [●](GRANULAR_MATRIX.md#scopes-and-parameters) = scoped mathematical/source evidence. — = not assessed or not populated. N/A = no fixed protocol. **✗** = refuted at the stated parameters; see [scoped obstructions](OBSTRUCTIONS.md).", ""]
import re
for domain in domains:
    selected = [x for x in ids if x.startswith(domain+".") and cats[x] == "mathematical"]
    if not selected:
        continue
    primary += [f"## {domain}", "", "| Capability ID | PRA | PA ε₀ | RCA₀ | WKL₀ | ACA₀ | ATR₀ | Π¹₁-CA₀ | Π¹₁-CA + BI | KP BH | Zₖ clock | Zₖ Laver | Zₖ collapse |",
                "|---|"+"---:|"*12]
    for line in matrix.splitlines():
        m = re.match(r"^\| \[([^]]+)\]", line)
        if m and m.group(1) in selected:
            primary.append(line)
    primary.append("")
primary += ["See the [full parameter and presentation notes](GRANULAR_MATRIX.md#scopes-and-parameters) for the meaning of checked scopes, and the [cross-cutting reading-strategy results](GRANULAR_MATRIX.md#cross-cutting-reading-strategy-evidence)."]
emit("MATHEMATICAL_MATRIX.md", "\n".join(primary)+"\n")
assert sum(1 for line in primary if line.startswith("| [")) == counts["mathematical"]
print(dict(counts))
