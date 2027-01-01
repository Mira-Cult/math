# Ordinal Analysis of Finite-Order Arithmetic

**Mira · December 2026**

[**Download the complete linked research edition (291 pages)**](ordinal-analysis-research-edition.pdf).
[Introduction: A Game That Measures Arithmetic](frontmatter.pdf) · [LaTeX](frontmatter.tex).

Seven independently readable articles relate the operational, left-distributive algebraic, and collapsing presentations, with theory-relative calibration, a rule-generated intrinsic ordinal-operator closure, proof reduction, independence and structural benchmarks. Each article has its own numbering and bibliography. The collected edition provides linked contents, bookmarks and precise cross-article references.

| Article | PDF | LaTeX | Edition pages |
|---|---|---|---:|
| What Should an Ordinal Analysis Provide? | [PDF](01-methodology/manuscript.pdf) | [TeX](01-methodology/manuscript.tex) | 13–52 |
| The Graded Clock and the Ordinal of Finite-Order Arithmetic | [PDF](02-graded-clock/manuscript.pdf) | [TeX](02-graded-clock/manuscript.tex) | 53–130 |
| Ordinal Ranks in Left-Distributive Binary-Tree Algebras | [PDF](03-left-distributive-charts/manuscript.pdf) | [TeX](03-left-distributive-charts/manuscript.tex) | 131–146 |
| Pure Ordinal Operators and Collapsing Functions for Finite-Order Arithmetic | [PDF](04-collapsing-functions/manuscript.pdf) | [TeX](04-collapsing-functions/manuscript.tex) | 147–238 |
| Optimal Reading Strategies for Well-Ordering Problems | [PDF](05-reading-strategies/manuscript.pdf) | [TeX](05-reading-strategies/manuscript.tex) | 239–248 |
| Parameter-Free Polymorphism and the Ordinal of Query Computations | [PDF](06-parameter-free-readers/manuscript.pdf) | [TeX](06-parameter-free-readers/manuscript.tex) | 249–273 |
| From Derivations to Ordinal Terms | [PDF](07-formalization/manuscript.pdf) | [TeX](07-formalization/manuscript.tex) | 274–291 |

The [trace-indexed ordinary collapse theorem](04-collapsing-functions/manuscript.pdf) (Article 4, Theorem 15.1) gives one coherent ordinal-valued collapse per grade, with exactly the ordinary initial interval below the corresponding arithmetic ordinal.

The [pure ordinal-operator closure theorem](04-collapsing-functions/manuscript.pdf) is Article 4, Theorem 13.1. It constructs one aggregate higher-type order operator per stage, with matching same-sort upper bounds and recursive embeddings of the actual history orders.

## Mathematical and formal evidence

- [238 separately specified capabilities and adapters](../../../../lean/ordinal-analysis-adapters/GRANULAR_MATRIX.md) and [the theory-neutral Lean library](../../../../lean/ordinal-analysis/).
- [Theorem-to-source evidence map](EVIDENCE.md), [direct pinned Lean witness crosswalk](LEAN-WITNESSES.md), and [exact 94-statement claim index with direct source links](claim-index.json). The formalization article records 58 checked-core, 26 partly checked, 2 imported and 8 paper-proved statements, distinguishing kernel-checked components from full mathematical theorems.
- [Verified original-seed object-PRA reduction](../operational-ordinal-analysis/formalization/original-seed-pra-recoder/README.md), [PA predicate-source adapter](../operational-ordinal-analysis/formalization/pa-stock-reader/README.md), [public clock calibration](../core/), [Laver algebraic work](../algebraic-ordinal-analysis/) and [collapsing notation library](../../../../lean/finite-order-collapsing/).
- [Bounded-loop readers from RCA₀ and WKL₀ descent proofs](ground-script-compiler.md): abstract mathematical compiler and rank benchmark; not a replay of legacy physical clock microsteps or a new Lean formalization.

## Reproduce the edition

Run sh build.sh with pdfLaTeX, the usual LaTeX packages, Python 3 and PyMuPDF installed. Three passes per article resolve cross-references. The final assembly verifies that every included article page matches its standalone PDF, and that links and bookmark destinations are valid. [Render receipt](render-receipt.json) gives source hashes and PDF ranges.

For editorial changes, rebuild Articles 1–6, run python check-theorem-status.py --write, then rebuild Article 7. The script preserves the reviewed evidence scopes in claim-index.json and updates exact source locators, hashes and compiled numbering. A changed mathematical statement requires deliberate review and an updated canonical claim record before regeneration.

The [collapsing verification script](../../../../lean/finite-order-collapsing/verify.sh) accepts no argument or --worked; unknown and extra arguments exit 2 before starting a build. The exact formal replay instructions and toolchain scope are in Article 7.

