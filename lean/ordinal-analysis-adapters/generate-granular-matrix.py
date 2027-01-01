#!/usr/bin/env python3
"""Render the complete capability matrix from explicit scoped evidence.

The evidence table is authoritative for populated cells. The Lean source
scan is authoritative for capability declaration anchors. No evidence is
inferred from a declaration name, and an incomplete legacy table cannot
silently overwrite the complete matrix.
"""
from pathlib import Path
from collections import Counter
import argparse
import csv
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CORE = ROOT.parent / "ordinal-analysis" / "OrdinalAnalysis"
THEORY = ["PRA", "PA ε₀", "RCA₀", "WKL₀", "ACA₀", "ATR₀", "Π¹₁-CA₀",
          "Π¹₁-CA+BI", "KP (BH)", "Zₖ clock", "Zₖ Laver", "Zₖ collapse"]
READING = ["Mathematical evidence"]
COMPONENT = ["Stock source admission", "Guarded target", "Caller-selected editor",
             "Funded wallet", "Paid script/dial", "Native chart", "Goodstein run",
             "Simple aggregate", "ACA₀ + fixed extra axiom", "Pure aggregate stage/cut",
             "Full ω-index Buchholz", "Structural positions", "Canonical ACA₀ reflection tower"]
SECTIONS = {"theory": THEORY, "reading": READING, "component": COMPONENT}
LABELS = dict(zip(THEORY, ["PRA", "PA (ε₀)", "RCA₀", "WKL₀", "ACA₀", "ATR₀", "Π¹₁-CA₀",
                           "Π¹₁-CA + BI", "KP (BH benchmark)", "Zₖ / Zω clock",
                           "Zₖ / Zω Laver", "Zₖ / Zω collapse"], strict=True))


def declaration_anchors(ids):
    found = {}
    for path in sorted(CORE.rglob("*.lean")):
        for i, line in enumerate(path.read_text().splitlines(), 1):
            m = re.match(r"^(?:structure|abbrev) Capability\.([\w.]+)", line)
            if not m:
                continue
            cid = m[1]
            if cid in found:
                raise SystemExit(f"duplicate canonical declaration: {cid}")
            found[cid] = f"../ordinal-analysis/OrdinalAnalysis/{path.relative_to(CORE).as_posix()}#L{i}"
    missing = set(ids) - found.keys()
    if missing:
        raise SystemExit(f"missing canonical declarations: {sorted(missing)}")
    return found


def load_evidence(ids):
    result = {}
    with (ROOT / "GRANULAR_EVIDENCE.tsv").open(newline="") as f:
        reader = csv.DictReader(f, delimiter="\t")
        if reader.fieldnames != ["section", "capability", "profile", "evidence"]:
            raise SystemExit("invalid evidence table header")
        for row in reader:
            section, cid, profile, val = (row[k] for k in reader.fieldnames)
            if section not in SECTIONS or cid not in ids or profile not in SECTIONS[section]:
                raise SystemExit(f"unknown evidence scope: {section}, {cid}, {profile}")
            key = (section, cid, profile)
            if key in result:
                raise SystemExit(f"duplicate evidence cell: {key}")
            if val == "—" or not val or "|" in val:
                raise SystemExit(f"empty or malformed evidence cell: {key}")
            if val != "N/A" and not any(mark in val for mark in ("✓", "●", "✗")):
                raise SystemExit(f"unclassified evidence cell: {key}")
            if "✓" in val and not re.search(r"\[✓[^\]]*\]\(", val):
                raise SystemExit(f"checked cell without source link: {key}")
            result[key] = val
    return result


def table(section, ids, anchors, evidence):
    cols = SECTIONS[section]
    out = ["| Capability ID | " + " | ".join(cols) + " |",
           "|---|" + ("---|" if section == "reading" else "---:|") * len(cols)]
    for cid in ids:
        cells = [evidence.get((section, cid, p), "—") for p in cols]
        if section != "theory" and all(c == "—" for c in cells):
            continue
        out.append(f"| [{cid}]({anchors[cid]}) | " + " | ".join(cells) + " |")
    return "\n".join(out)


def summary(ids, evidence):
    totals = {}
    for p in THEORY:
        vals = [v for (section, cid, profile), v in evidence.items()
                if section == "theory" and p == profile and v != "N/A"]
        c = Counter("checked" if "✓" in v else "paper" if "●" in v else "refuted" for v in vals)
        totals[p] = (c["checked"], c["paper"], c["refuted"], len(vals))
    out = [f"**{len(ids)} independent capability IDs; {sum(c[3] for c in totals.values())} populated theory-profile cells.**",
           "", "| Theory and particular analysis | Checked cells | Mathematical evidence only | Refuted only | Total populated |",
           "|---|---:|---:|---:|---:|"]
    out.extend("| " + LABELS[p] + " | " + " | ".join(map(str, totals[p])) + " |" for p in THEORY)
    out += ["", "Counts report linked evidence at its stated scopes, rather than a completeness score. "
                 "A mixed cell counts once as checked; separate scopes are linked in the full matrix. "
                 "Cross-cutting and component profiles are tabulated separately."]
    return "\n".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify generated files without editing")
    args = parser.parse_args()
    ids = json.loads((ROOT / "CAPABILITY_IDS.json").read_text())
    if len(ids) != len(set(ids)):
        raise SystemExit("duplicate capability ID")
    anchors = declaration_anchors(ids)
    evidence = load_evidence(set(ids))
    domains = list(dict.fromkeys(cid.split(".")[0] for cid in ids))
    theory = []
    for domain in domains:
        group = [cid for cid in ids if cid.startswith(domain + ".")]
        theory.append(f"### {domain}\n\n{len(group)} independent IDs in this domain.\n\n"
                      + table("theory", group, anchors, evidence))
    rendered = (ROOT / "GRANULAR_TEMPLATE.md").read_text()
    for key, val in {"CAPABILITY_COUNT": str(len(ids)), "THEORY_TABLES": "\n\n".join(theory),
                     "READING_TABLE": table("reading", ids, anchors, evidence),
                     "COMPONENT_TABLE": table("component", ids, anchors, evidence)}.items():
        token = "{{" + key + "}}"
        if rendered.count(token) != 1:
            raise SystemExit(f"missing or repeated template placeholder: {token}")
        rendered = rendered.replace(token, val)
    readme = ROOT / "README.md"
    start, end = "<!-- PROFILE SUMMARY START -->", "<!-- PROFILE SUMMARY END -->"
    current = readme.read_text()
    if current.count(start) != 1 or current.count(end) != 1:
        raise SystemExit("README summary markers not found uniquely")
    head, tail = current.split(start, 1)
    _, foot = tail.split(end, 1)
    outputs = {
        ROOT / "GRANULAR_MATRIX.md": rendered,
        readme: head + start + "\n" + summary(ids, evidence) + "\n" + end + foot,
        CORE.parent / "MatrixAudit.lean": "import OrdinalAnalysis\n\nset_option warningAsError true\n\n"
        + "\n".join("#check OrdinalAnalysis.Capability." + cid for cid in ids) + "\n",
    }
    mismatches = [str(p.relative_to(ROOT.parent)) for p, data in outputs.items()
                  if not p.exists() or p.read_text() != data]
    if args.check and mismatches:
        raise SystemExit("stale generated files: " + ", ".join(mismatches))
    if not args.check:
        for p, data in outputs.items():
            p.write_text(data)
    subprocess.run([sys.executable, str(ROOT / "generate-capability-categories.py")]
                   + (["--check"] if args.check else []), check=True)
    print(f"{len(ids)} matrix IDs; {sum(k[0] == 'theory' and v != 'N/A' for k, v in evidence.items())} "
          f"theory evidence cells; {sum(k[0] == 'reading' for k in evidence)} reading cells; "
          f"{sum(k[0] == 'component' for k in evidence)} component cells")


if __name__ == "__main__":
    main()
