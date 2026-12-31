#!/usr/bin/env python3
"""Generate a readable guide with exact source excerpts for every canonical ID."""
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parent
core = root.parent / "ordinal-analysis" / "OrdinalAnalysis"
ids = json.loads((root / "CAPABILITY_IDS.json").read_text())
rows = [line.split("\t", 1) for line in (root / "CAPABILITY_EXPLANATIONS.tsv").read_text().splitlines() if line]
explanations = dict(rows)
assert len(rows) == len(explanations) == len(ids)
assert set(explanations) == set(ids)

canonical = {}
ordinary = {}
for path in sorted(core.rglob("*.lean")):
    lines = path.read_text().splitlines()
    for i, line in enumerate(lines):
        m = re.match(r"^(structure|abbrev) ([\w.]+)", line)
        if not m:
            continue
        name = m[2]
        j = i + 1
        while j < len(lines) and lines[j].strip() and not re.match(r"^(end |namespace |/--|theorem |def |structure |abbrev |open )", lines[j]):
            j += 1
        excerpt = (path.relative_to(core).as_posix(), i+1, j, "\n".join(lines[i:j]))
        if name.startswith("Capability."):
            key = name.removeprefix("Capability.")
            if key in ids:
                assert key not in canonical, key
                canonical[key] = excerpt
        else:
            ordinary.setdefault(name, []).append(excerpt)
assert set(canonical) == set(ids)
def link(e):
    path, start, end, _ = e
    return f"../ordinal-analysis/OrdinalAnalysis/{path}#L{start}-L{end}"
def alias_target(e):
    match = re.search(r":=\s*@OrdinalAnalysis\.(Operational\.)?(\w+)\s*$", e[3])
    if not match:
        return None
    targets = ordinary[match[2]]
    if match[1]:
        targets = [t for t in targets if t[0] == "Operational.lean"]
    assert len(targets) == 1, (e, targets)
    return targets[0]

domains = {
    "Derivation": "What counts as a proof, how judgment and formula syntax are interpreted, and how actual proof data is moved between calculi. A proof in Prop, existence of proof data, and a computable proof producer are separate.",
    "Justification": "What the host mathematics or a nominated weak object theory actually proves. A relative-WF implication is not a proof of its premise. The base, exact formula, checker, and interpretation are inputs, not inferred from the theory name.",
    "Notation": "The legal carrier and strict relation, decision tests, maps between presentations, fundamental sequences and semantically specified operations. An embedding, an isomorphism, and equality of ordinal suprema are different.",
    "Reduction": "The genuine compiler, runtime invariants, dialogue ports, local descent, reduction families and transport between source presentations. These laws concern the actual transitions at a fixed interface, not an unrelated simulation with the same ordinal.",
    "Calibration": "Upper and lower bounds, exact rank cuts, selected representatives and comparisons of actual rank families. The rank order, successor, equivalence and realization type are nominated parameters.",
    "Realization": "Numerical syntax, computation models, encodings, and exact programs implementing nominated mathematical functions. A typed input guarantee is weaker than correctness on all raw numbers. A NumericABI is not automatically primitive recursive.",
    "Strategy": "Properties of a fixed information problem and actual strategy transcript trees. The intrinsic minima are mathematical capabilities, not a fourth competing ordinal analysis.",
    "Operator": "Functorial order transformations and transformations of those functors, with finite support and well-order preservation separated. Dilator and ptyx-style witnesses require their actual support and naturality laws.",
    "Resource": "Natural-number bounds on specified admitted traces, histories, and static source width, together with sharpness when attained. These are distinct from ordinal rank.",
    "Strength": "Applications to formula independence and witness bounds, tied to specified theories, formulas, truth predicates and semantics.",
}
tick = chr(96)
fence = tick * 3
out = [
    "# Complete ordinal-analysis capability guide",
    "",
    f"**{len(ids)} separate contracts.** This guide explains every canonical ID in the [matrix](GRANULAR_MATRIX.md). Each entry gives its mathematical purpose and the exact Lean declaration, with all of its parameters and fields. It is a reference for implementers and readers, not a claim that any particular analysis satisfies all entries.",
    "",
    "## How to read a capability",
    "",
    "- The [mathematical / implementation / protocol classification](CAPABILITY_CATEGORIES.md) separates what is studied mathematically from the machinery used to certify it.",
    "- An ID such as Calibration.ExactRankSelector is shorthand for OrdinalAnalysis.Capability.Calibration.ExactRankSelector.",
    "- A proposition-valued structure or abbreviation is a law or existence claim. A data-valued structure can additionally supply an operation, e.g. a quotation, compiler, or program index. Lean data can still be noncomputable; an interpreted syntax and computation law are needed for executability.",
    "- Parameters such as the source calculus, order, formula, runtime, numerical ABI, rank comparison, resource cost, and realization family are part of the claim. Two witnesses can satisfy the same contract with different parameters.",
    "- The matrix's ✓ denotes an exact installed Lean witness and ● a scoped mathematical/source result. This guide describes the contracts themselves, not their coverage.",
    "- Code blocks are excerpts from the actual source with its imports and namespace context omitted. Canonical aliases include the underlying declaration. The code is authoritative if a prose summary leaves a detail implicit.",
    "",
    "### Common parameter types",
    "",
    "| Type | Meaning |",
    "|---|---|",
    "| [Calculus, JudgmentPresentation, CalculusSemantics](../ordinal-analysis/OrdinalAnalysis/Derivations.lean) | Explicit proof data/checking, Prop-valued object derivability, and independently selected model semantics. |",
    "| [Order, NumericABI](../ordinal-analysis/OrdinalAnalysis/Spec.lean) | Legal codes and strict comparison; a separately interpreted total numerical program syntax. |",
    "| [Signature, Target, Machine, MachineEncoding, WeakBasePresentation](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | Actual proof/runtime types, abstract transition semantics, implementation, its coding boundary, and object-base proof checker. |",
    "| [ComputationPresentation, GraphFunctionRealization](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean) | A concrete machine/index evaluation relation and a witness of computation by that relation. |",
    "| [CodeEncoding, RawFunctionRealization](../ordinal-analysis/OrdinalAnalysis/Realization.lean) | Canonical typed/raw codec and exact raw numerical behavior. |",
    "| [NamedBase, FormulaMeaning](../ordinal-analysis/OrdinalAnalysis/Justification.lean) | Base presentation and literal formula-to-mathematics identification. |",
    "| [RuleFamily](../ordinal-analysis/OrdinalAnalysis/Families.lean) | Independently specified indexed legal rule systems. |",
    "| [ReadingProblem](../ordinal-analysis/OrdinalAnalysis/Strategies.lean) | Oracle, transcript, answer and correctness specification for strategy comparisons. |",
    "| [OrderFunctor, HigherOperator](../ordinal-analysis/OrdinalAnalysis/Operators.lean) | Maps of orders and maps of such functors, with explicit laws. |",
    "| [OrdinalNotation, OrdinalExpr](../ordinal-analysis/OrdinalAnalysis/Notation.lean) | A presentation and its type of legal names; ordinal assignments remain independent of syntax. |",
    "| [OperatorSignature, OperatorTerm, OperatorInterpretation](../ordinal-analysis/OrdinalAnalysis/Autonomous.lean) | A fixed typed constructor grammar and its structural interpretation, kept separate from the analyzed calculus. |",
    "| [Registry](../ordinal-analysis/OrdinalAnalysis/Registry.lean) and [Adapters](../ordinal-analysis/OrdinalAnalysis/Adapters.lean) | How a particular analysis/profile supplies capability dictionaries and invokes supported operations. |",
    "",
    "Jump to " + " · ".join(f"[{d}](#{d.lower()})" for d in domains),
]
last = None
expanded = 0
for key in ids:
    domain = key.split(".")[0]
    if domain != last:
        out.extend(["", f"## {domain}", "", f"{sum(k.startswith(domain+'.') for k in ids)} contracts. {domains[domain]}"])
        last = domain
    e = canonical[key]
    out.extend(["", f"### {key}", "", explanations[key], "", f"[Canonical Lean definition]({link(e)})", "", "<details>", "<summary>Exact declaration and parameters</summary>", "", fence+"lean", e[3], fence])
    target = alias_target(e)
    if target:
        expanded += 1
        out.extend(["", f"Underlying declaration: [source]({link(target)})", "", fence+"lean", target[3], fence])
    out.extend(["", "</details>"])
out.extend(["", "## Regeneration", "", "Run python3 generate-capability-guide.py after editing the canonical ID manifest, prose explanations or corresponding definitions. The generator rejects missing or duplicate explanations and missing or ambiguous canonical declarations."])
(root / "CAPABILITY_GUIDE.md").write_text("\n".join(out) + "\n")
print(f"Verified {len(ids)} complete explanations and source-linked declarations; expanded {expanded} canonical aliases.")
