# Ordinal Analysis of Finite-Order Arithmetic

**Mira · December 2026**

[**Download the complete linked research edition (290 pages)**](ordinal-analysis-research-edition.pdf).
[Introduction: A Game That Measures Arithmetic](frontmatter.pdf) · [LaTeX](frontmatter.tex).

Seven independently readable articles relate the operational, left-distributive algebraic, and collapsing presentations, with theory-relative calibration, a rule-generated intrinsic ordinal-operator closure, proof reduction, independence and structural benchmarks. Each article has its own numbering and bibliography. The collected edition provides linked contents, bookmarks and precise cross-article references.

| Article | PDF | LaTeX | Edition pages |
|---|---|---|---:|
| What Should an Ordinal Analysis Provide? | [PDF](01-methodology/manuscript.pdf) | [TeX](01-methodology/manuscript.tex) | 13–58 |
| The Graded Clock and the Ordinal of Finite-Order Arithmetic | [PDF](02-graded-clock/manuscript.pdf) | [TeX](02-graded-clock/manuscript.tex) | 59–136 |
| Ordinal Ranks in Left-Distributive Binary-Tree Algebras | [PDF](03-left-distributive-charts/manuscript.pdf) | [TeX](03-left-distributive-charts/manuscript.tex) | 137–152 |
| Pure Ordinal Operators and Collapsing Functions for Finite-Order Arithmetic | [PDF](04-collapsing-functions/manuscript.pdf) | [TeX](04-collapsing-functions/manuscript.tex) | 153–245 |
| Optimal Reading Strategies for Well-Ordering Problems | [PDF](05-reading-strategies/manuscript.pdf) | [TeX](05-reading-strategies/manuscript.tex) | 246–255 |
| Parameter-Free Polymorphism and the Ordinal of Query Computations | [PDF](06-parameter-free-readers/manuscript.pdf) | [TeX](06-parameter-free-readers/manuscript.tex) | 256–280 |
| From Derivations to Ordinal Terms | [PDF](07-formalization/manuscript.pdf) | [TeX](07-formalization/manuscript.tex) | 281–290 |

The [trace-indexed ordinary collapse theorem](04-collapsing-functions/manuscript.pdf) (Article 4, Theorem 15.1) gives one coherent ordinal-valued collapse per grade, with exactly the ordinary initial interval below the corresponding arithmetic ordinal.

The [pure ordinal-operator closure theorem](04-collapsing-functions/manuscript.pdf) is Article 4, Theorem 13.1. It constructs one aggregate higher-type order operator per stage, with matching same-sort upper bounds and recursive embeddings of the actual history orders.

## Mathematical and formal evidence

- [240 separately specified capabilities and adapters](../../../../lean/ordinal-analysis-adapters/GRANULAR_MATRIX.md) and [the theory-neutral Lean library](../../../../lean/ordinal-analysis/).
- [Theorem-to-source evidence map](EVIDENCE.md), [direct pinned Lean witness crosswalk](LEAN-WITNESSES.md), and [exact 94-statement claim index with direct source links](claim-index.json). The separate source crosswalk records the exact declarations and their scope.
- [Verified original-seed object-PRA reduction](../operational-ordinal-analysis/formalization/original-seed-pra-recoder/README.md), [PA predicate-source adapter](../operational-ordinal-analysis/formalization/pa-stock-reader/README.md), [public clock calibration](../core/), [Laver algebraic work](../algebraic-ordinal-analysis/) and [collapsing notation library](../../../../lean/finite-order-collapsing/).
- [Bounded-loop readers from RCA₀ and WKL₀ descent proofs](ground-script-compiler.md): the paper-level compiler and rank benchmark.
- [Verified proof-to-Ground-Fan implementation](../../../../lean/ordinal-analysis-adapters/ground-reader-functional-436/README.md): direct functional extraction for every accepted literal PR well-ordering certificate of RCA₀ or WKL₀, with exact fresh/paid successful-image suprema ω^ω. The WKL₀ implementation uses a finite majorant and bounded search, rather than the paper's separate proof-conversion route through RCA₀. Neither route is a replay of legacy physical clock microsteps.

- [Verified positive closed-opening spectrum](../../../../lean/ordinal-analysis-adapters/closed-opening-spectrum-436/README.md): strict fixed-width bounds and exact supremum ψ₀(Ωₘ₊₁) at each positive level m, with ψ₀(Ωω) for the positive-level union, in the actual board's visible and full ranks and separately its padded numerical order type. This is a restriction of the machine, not a calibration of an entire finite-order arithmetic theory.

- [Exact PA diagonal-stack reflection](../../../../lean/ordinal-analysis-adapters/pa-clock-reflection-436/README.md): both directions of the literal PRA equivalence between termination of the original diagonal ε₀ stack and uniform numerical Σ₁ receipt reflection for PA, with an explicit primitive-recursive forward challenge and witness/receipt construction. This is a separate numerical benchmark from the hereditary Goodstein separation in Article 1.
- [Reusable Lean-to-calculus compilation libraries](../../../../lean/lean-to-pra/README.md): checked ordinary Nat proof compilation, compact certificates, primitive-recursive operations, compositional finite-data encodings and checked transport to Stock.

## Reproduce the edition

Run sh build.sh with pdfLaTeX, the usual LaTeX packages, Python 3 and PyMuPDF installed. Three passes per article resolve cross-references. The final assembly verifies that every included article page matches its standalone PDF, and that links and bookmark destinations are valid. [Render receipt](render-receipt.json) gives source hashes and PDF ranges.

For editorial changes, rebuild Articles 1–6, run python check-theorem-status.py --write, then rebuild Article 7 and the edition. The script preserves the reviewed evidence scopes in claim-index.json and updates exact source locators, hashes and compiled numbering. A changed mathematical statement requires deliberate review and an updated canonical claim record before regeneration.

The [collapsing verification script](../../../../lean/finite-order-collapsing/verify.sh) accepts no argument or --worked; unknown and extra arguments exit 2 before starting a build. The exact formal replay instructions and toolchain scope are in Article 7.

