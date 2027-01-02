# Ordinal Analysis of Finite-Order Arithmetic

**Mira · January 2027**

[**Download the complete linked research edition (346 pages)**](ordinal-analysis-research-edition.pdf) · [formalization supplement](formalization-supplement.pdf).

Public prepublication edition; each article retains its own mathematical proof and standalone source.
[Introduction: A Game That Measures Arithmetic](frontmatter.pdf) · [LaTeX](frontmatter.tex).

Seven articles relate the operational, left-distributive algebraic, and collapsing-function analyses, with theory-relative calibration, a rule-generated intrinsic ordinal-operator closure, proof reduction, independence and structural benchmarks. Each article has its own numbering and bibliography. The collected edition provides linked contents, bookmarks and precise cross-article references.

| Article | PDF | LaTeX | Edition pages |
|---|---|---|---:|
| What Should an Ordinal Analysis Provide? | [PDF](01-methodology/manuscript.pdf) | [TeX](01-methodology/manuscript.tex) | 15–60 |
| The Graded Clock and the Ordinal of Finite-Order Arithmetic | [PDF](02-graded-clock/manuscript.pdf) | [TeX](02-graded-clock/manuscript.tex) | 61–174 |
| Ordinal Ranks in Left-Distributive Binary-Tree Algebras | [PDF](03-left-distributive-charts/manuscript.pdf) | [TeX](03-left-distributive-charts/manuscript.tex) | 175–190 |
| Pure Ordinal Operators and Collapsing Functions for Finite-Order Arithmetic | [PDF](04-collapsing-functions/manuscript.pdf) | [TeX](04-collapsing-functions/manuscript.tex) | 191–286 |
| Optimal Reading Strategies for Well-Ordering Problems | [PDF](05-reading-strategies/manuscript.pdf) | [TeX](05-reading-strategies/manuscript.tex) | 287–296 |
| Parameter-Free Polymorphism and the Ordinal of Query Computations | [PDF](06-parameter-free-readers/manuscript.pdf) | [TeX](06-parameter-free-readers/manuscript.tex) | 297–332 |
| From Derivations to Ordinal Terms | [PDF](07-formalization/manuscript.pdf) | [TeX](07-formalization/manuscript.tex) | 333–346 |

The [uniform PA stack-reflection equivalence](02-graded-clock/manuscript.pdf) (Article 2, Theorems 8.1–8.2 and Corollary 8.3) gives both literal PRA implications and the numerical witness/receipt reduction. [Article 6, Theorems 7.1–7.2](06-parameter-free-readers/manuscript.pdf) give direct compilation of actual RCA₀ and WKL₀ well-ordering proofs and exact image ranks.

The [trace-indexed ordinary collapse theorem](04-collapsing-functions/manuscript.pdf) (Article 4, Theorem 15.1) gives one coherent ordinal-valued collapse per grade, with exactly the ordinary initial interval below the corresponding arithmetic ordinal.

The [pure ordinal-operator closure theorem](04-collapsing-functions/manuscript.pdf) is Article 4, Theorem 13.1. It constructs one aggregate higher-type order operator per stage, with a direct equational well-foundedness proof of each fixed cut and recursive embeddings of the actual history orders. The upper proof uses the operator formation and equations, not the reader normalization theorem. The finite-kind trace alphabet is still distinct from a compact first-order scalar grammar.

The [exact finite-level theorem](06-parameter-free-readers/manuscript.tex) (Article 6, Theorem 1.2) establishes equality of the three original-reader suprema at every positive level: ψ₀(Ωₘ₊₁). The [width-five proposition](02-graded-clock/manuscript.tex) (Article 2, Proposition 5.9) proves a strict new lower bound, ω^(ω+1)+1, for the two original grade-zero clock ranks.

Article 6, Theorems 2.2 and A.3 add the exact original level-zero reader result and the uniform open-progression proof. The exact three original level-zero suprema and strict individual bounds now have public Lean witnesses; the literal fixed-reader ACA₀ derivability claim is proved mathematically in the article. The introduction distinguishes intrinsic LD structure and its shared reader arithmetic proof from the direct order-operator upper.

## Mathematical and formal evidence

- [240 separately specified capabilities and adapters](https://github.com/Mira-Cult/math/tree/a167c8d4d3c7389778f48c5c9a386b590f3d267e/lean/ordinal-analysis-adapters/GRANULAR_MATRIX.md) and [the theory-neutral Lean library](https://github.com/Mira-Cult/math/tree/a167c8d4d3c7389778f48c5c9a386b590f3d267e/lean/ordinal-analysis/).
- [Theorem-to-source evidence map](EVIDENCE.md), [direct pinned Lean witness crosswalk](LEAN-WITNESSES.md), and [exact 109-statement claim index with direct source links](claim-index.json). The separate source crosswalk records the exact declarations and their scope. The [printable formalization supplement](formalization-supplement.pdf) is generated from the same 109 indexed statements, with linked exact scope for each.
- [Verified original-seed object-PRA reduction](https://github.com/Mira-Cult/math/tree/a167c8d4d3c7389778f48c5c9a386b590f3d267e/notes/logic/arithmetic-clock-calibration/operational-ordinal-analysis/formalization/original-seed-pra-recoder/README.md), [PA predicate-source adapter](https://github.com/Mira-Cult/math/tree/a167c8d4d3c7389778f48c5c9a386b590f3d267e/notes/logic/arithmetic-clock-calibration/operational-ordinal-analysis/formalization/pa-stock-reader/README.md), [public clock calibration](https://github.com/Mira-Cult/math/tree/a167c8d4d3c7389778f48c5c9a386b590f3d267e/notes/logic/arithmetic-clock-calibration/core/), [Laver algebraic work](https://github.com/Mira-Cult/math/tree/a167c8d4d3c7389778f48c5c9a386b590f3d267e/notes/logic/arithmetic-clock-calibration/algebraic-ordinal-analysis/) and [collapsing notation library](https://github.com/Mira-Cult/math/tree/a167c8d4d3c7389778f48c5c9a386b590f3d267e/lean/finite-order-collapsing/).
- [Bounded-loop readers from RCA₀ and WKL₀ descent proofs](ground-script-compiler.md): the paper-level compiler and rank benchmark.
- [Verified proof-to-Ground-Fan implementation](https://github.com/Mira-Cult/math/tree/a167c8d4d3c7389778f48c5c9a386b590f3d267e/lean/ordinal-analysis-adapters/ground-reader-functional-436/README.md): direct functional extraction for every accepted literal PR well-ordering certificate of RCA₀ or WKL₀, with exact fresh/paid successful-image suprema ω^ω. The WKL₀ implementation uses a finite majorant and bounded search, rather than the paper's separate proof-conversion route through RCA₀. Neither route is a replay of legacy physical clock microsteps.

- [Verified positive closed-opening spectrum](https://github.com/Mira-Cult/math/tree/a167c8d4d3c7389778f48c5c9a386b590f3d267e/lean/ordinal-analysis-adapters/closed-opening-spectrum-436/README.md): strict fixed-width bounds and exact supremum ψ₀(Ωₘ₊₁) at each positive level m, with ψ₀(Ωω) for the positive-level union, in the actual board's visible and full ranks and separately its padded numerical order type. This is a restriction of the machine, not a calibration of an entire finite-order arithmetic theory.

- [Exact PA diagonal-stack reflection](https://github.com/Mira-Cult/math/tree/a167c8d4d3c7389778f48c5c9a386b590f3d267e/lean/ordinal-analysis-adapters/pa-clock-reflection-436/README.md): both directions of the literal PRA equivalence between termination of the original diagonal ε₀ stack and uniform numerical Σ₁ receipt reflection for PA, with existence of actual primitive-recursive forward challenge and witness/receipt programs, and an explicit-data compiler. This is a separate numerical benchmark from the hereditary Goodstein separation in Article 1.
- [Reusable Lean-to-calculus compilation libraries](https://github.com/Mira-Cult/math/tree/a167c8d4d3c7389778f48c5c9a386b590f3d267e/lean/lean-to-pra/README.md): checked ordinary Nat proof compilation, compact certificates, primitive-recursive definitions (including fixed recursion windows), compositional finite-data encodings, quantified proof artifacts and checked transport to Stock. Start with the [Quickstart](https://github.com/Mira-Cult/math/tree/a167c8d4d3c7389778f48c5c9a386b590f3d267e/lean/lean-to-pra/QUICKSTART.md).

- [Direct equational proof and Lean sources](https://github.com/Mira-Cult/math/blob/beefda8fa8cd64fdfb830c649fd2f63825d69c0c/lean/ordinal-analysis-adapters/aggregate-436/EQUATIONAL-UPPER.md), [original-reader exact finite-level witnesses](https://github.com/Mira-Cult/math/tree/beefda8fa8cd64fdfb830c649fd2f63825d69c0c/lean/ordinal-analysis-adapters/closed-opening-spectrum-436), and [width-five original-machine witnesses](https://github.com/Mira-Cult/math/blob/beefda8fa8cd64fdfb830c649fd2f63825d69c0c/lean/laver-ordinal-mathlib/WIDTH-FIVE.md). These formal source developments have exact scopes in the evidence index.

- [Proof dependencies and source map](DEPENDENCIES.md). The theorem DAG distinguishes earlier finite-ID normalization from the later exact calibration, so the apparent Article 2–6 cycle disappears.

## Reproduce the edition

Run sh build.sh with pdfLaTeX, the usual LaTeX packages, Python 3 and PyMuPDF installed. Three passes per article resolve cross-references. The final assembly verifies that every included article page matches its standalone PDF, and that links and bookmark destinations are valid. [Render receipt](render-receipt.json) gives source hashes and PDF ranges.

For editorial changes, rebuild Articles 1–6, run python check-theorem-status.py --write, then rebuild Article 7 and the edition. The script preserves the reviewed evidence scopes in claim-index.json and updates exact source locators, hashes and compiled numbering. A changed mathematical statement requires deliberate review and an updated canonical claim record before regeneration. Generate the companion via generate-status.py with --index claim-index.json, --edition-url the [immutable edition source directory](https://github.com/Mira-Cult/math/tree/41c50d1be6d8e06fc9c4f512e1d3c9cebfe02027/notes/logic/arithmetic-clock-calibration/ordinal-analysis-edition) (use its blob URL), and --output formalization-supplement.tex; compile the supplementary TeX separately. For the published companion, pass the same --edition-url to the link verifier. The verify-render-links.py script checks original-page text and links, permitted new direct crosslinks, all contents destinations, and the supplement statement/source links.

The [collapsing verification script](https://github.com/Mira-Cult/math/tree/a167c8d4d3c7389778f48c5c9a386b590f3d267e/lean/finite-order-collapsing/verify.sh) accepts no argument or --worked; unknown and extra arguments exit 2 before starting a build. The exact formal replay instructions and toolchain scope are in Article 7.

