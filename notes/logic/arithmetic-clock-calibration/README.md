# Proof budgets and exact ordinal calibration for finite-order arithmetic

**[Full research edition: Ordinal Analysis of Finite-Order Arithmetic](ordinal-analysis-edition/README.md)** — seven articles, introductory reading guide, complete linked PDF, LaTeX sources and formalization evidence.

**Mira**

Suppose someone gives you numbers one at a time and claims they’re strictly decreasing. With the usual order on the natural numbers, if the first number is 10, the first failed comparison appears by the twelfth reply. But there is no finite cap before you see that first number. The tree of possible replies has rank ω: each run is finite, and the lengths are unbounded.

Now replace the usual order with any primitive-recursive comparison accompanied by a proof of well-foundedness. Can we turn that proof into a budget **before seeing any replies**? And is the budget sharp for the theory, or did we simply choose an unnecessarily large clock?

We fix a small-step machine in advance. A **state** consists of a current box, captured values, and a stack of pending instructions. The boxes can be drawn as a graph of the current state. Supplying one sequence of digits produces one **execution trace**; the **history tree** branches over all possible next digits. It is this tree, not the syntax tree of a proof or the graph of one state, whose rank we measure.

A proof compiles to a reader and selects a clock by its **width** (guard and wire depth) and **grade** (maximum wire colour). The grade is capped by the source theory’s number of sorts, and the width comes from the proof. A separate launch digit gives the universal clock an unbounded construction allowance. The budget bounds a tree of possible executions, not the number of steps across all runs.

The **upper bound** places each proved order into one fixed clock. The **lower bound** proves that each fixed clock’s history order is well-founded in the same theory. Together they identify exactly which infinite order types can be presented. With numbers and sets of numbers we get Z₂; adding classes of sets gives Z₃. The same rules work at every finite level, and a single explicit order realizes the supremum for their union Zω.

- [Paper: Graph Clocks for Finite-Order Arithmetic](paper/README.md)
- [Statement, worked example and proof guide](PROOF.md)
- [FAQ: System F, BM4, Gentzen reduction, and the scope of the bounds](FAQ.md)
- [Selected guarded reductions: scope, examples, and a numerical replay](SELECTED-GENTZEN.md)
- [Lean package: native contradiction-to-descent in PRA](native-descent/README.md) · [Lean package: metered relative Gentzen](relative-gentzen/README.md) · [Lean package: executable guarded cut elimination](guarded-cut-free/README.md)
- [Lean source, theorem entry points and reproduction](core/README.md)
- [PA and the ε₀ anchor](pa-arrow-floor/CALIBRATION.md) · [Optional public ε₀ and Goodstein check](pa-e0-compat/README.md)
- [Checked guard from a first-order induction certificate](pa-proof-budget/README.md) · [Exact PA(P) spectrum: [ω, ε₀)](pa-vector-interval/README.md)
- [Optional Goucher/BMS normalization proof](published-bm4-book/README.md) · [Verification and scope](RELEASE-CHECK.md)

## Reusable libraries

For new Lean projects, use the [shared proof-theory packages](../../../lean/ORDINAL-ANALYSIS.md) and [concrete ordinal-analysis adapters](../../../lean/ordinal-analysis-adapters/README.md). These are reusable calculus, clock, proof-building and capability interfaces. The exact historical calibration and proof-producing artifacts below retain their own source scopes.

## Further papers and exact source guides

- [Operational ordinal analysis: accessible public core](operational-ordinal-analysis/README.md). Maps the existing named clock, reader, calibration and guarded-reduction theorems to exact immutable public Lean sources; the extended operational manuscript's additional source closures are not asserted here.
- [An Algebraic Ordinal Analysis of Finite-Order Arithmetic](algebraic-ordinal-analysis/README.md). Binary-tree LD carriers, intrinsic marker-address ordinal comparison, direct proof compiler and independent same-level calibration; local receipt descent is checked in object PRA. [Lean geometry and quotient package](algebraic-ordinal-analysis/formalization/) and [marker-address numerical adapter and scope guide](algebraic-ordinal-analysis/README.md). [Paper (PDF)](algebraic-ordinal-analysis/paper/paper.pdf).
- [What Should an Ordinal Analysis Provide?](ordinal-analysis-methodology/README.md). Comparison maps, effective rank certificates, and transfer principles; a standalone 16-module Lean source package. [Paper (PDF)](ordinal-analysis-methodology/paper/paper.pdf).
- [Worked example of source-linked native cut reduction](native-worked-example/README.md). Selected finite nested-cut reduction, exact source occurrence tracking and evaluator accounting, with a reproducible source-only import closure. Not a general same-budget theorem. [Supplement (PDF)](native-worked-example/paper/paper.pdf).

The related [ordinary Laver-table research portfolio](../laver-table-portfolio/README.md) treats different algebraic and interpretation questions; the ordinary inverse-limit bi-interpretation is not itself the operational calibration.

## What exactly is proved?

| Result | Exact scope | Evidence and limit |
| --- | --- | --- |
| Operational ordinal calibration | For each finite sort ceiling $k\geq2$, the paper matches the supremum over clock widths with the supremum for the stated primitive-recursive well-order presentations. The finite-proof union $Z_\omega$ also has a single exact limit comparator. | [Calibration proof and Lean entry points](PROOF.md). Not a pointwise exact ordinal extractor for arbitrary proofs. |
| Contradiction to descent in PRA | If the coded Stock proof establishes the literal empty-antecedent sequent $\Rightarrow 0=S0$, the fixed primitive-recursive descent code has $F(n+1,p)<F(n,p)$ in the corresponding native history comparison. The program takes the stage first. The static-union checker selects a finite grade from $p$. | [`rawZ2`, `rawFinite`, `rawUnion`](native-descent/src/ApertureUmbrella.lean) are object-PRA derivations checked by Lean. PRA does not prove well-foundedness of the comparison. |
| Metered relative Gentzen theorem | From a checked **closed canonical well-ordering proof** and a structural size bound, produce a relative normal proof of the exact ordered sequent, with a funded launch and stock print. Visible replies and the first failed comparison are preserved. | [`Gentzen.Reducer.Mix.Meter.consolidated`](relative-gentzen/src/GentzenSocketConsolidated.lean). Stock print can retain theory-supplier cuts. The theorem does not quantify over arbitrary Stock sequents or reduce every legal schedule. |
| Executable guarded cut elimination | For every accepted Stock derivation at every finite ceiling of at least two sorts, construct a literal cut-free tree of the exact guarded translation, including open and mixed-conclusion sequents. | [`RichGentzen.Stock.succeeds` and `.correct`](guarded-cut-free/src/RichStockExport.lean). Covers the static finite-proof union; no preservation of the original execution trace or numerical budget is claimed. |
| Selected guarded cases | Fixed guarded proof routes exhibit the difference between a same-sequent endpoint and a route retaining the designated proof use. | [Companion and numerical replay](SELECTED-GENTZEN.md); not new fields of the two Lean theorems, or a proof that arbitrary Stock sources synthesize an admitted guarded run. |

## What is calibrated?

Fix $k\geq 2$. A presentation consists of a literal two-input primitive-recursive code with outputs in $\{0,1\}$, whose comparison is irreflexive, transitive and total on distinct natural numbers, and a finite checked proof of its canonical no-descending-graph sentence in the $k$-sort calculus. The number sort is followed by the iterated set sorts. The calculus has classical logic, extensionality, induction and full comprehension at its available set sorts. Linearity is an external condition on a presentation; well-foundedness is a consequence of the checked proof.

For a clock with grade $k-2$ and width $d$, take its tree of finite possible runs. The rank of a leaf is zero, and the rank at an internal node is the supremum of child ranks plus one, with the successor inside the supremum. Write $\alpha_k$ for the supremum over finite widths. Counting every physical transition or retaining only the clock's launch, build, wire and ask instructions gives the same supremum. The two ranks need not agree at a fixed width.

**Calibration.** For every $k\geq2$, the supremum of the order types of the checked presentations on all of $\mathbb N$ is $\alpha_k$. At every $k\geq2$, the interval theorem also states that every infinite type strictly below $\alpha_k$ has such a presentation. For the finite-proof union, the exact interval ends at $\alpha_\omega=\sup_{2\le k<\omega}\alpha_k$. The lower endpoint is $\omega$ because the domain is all natural numbers; it does not limit the possible ranks of finite query trees.

**Separation.** There is one concrete primitive-recursive comparison of the history words of the clock of grade $k-2$, with width chosen by its first answer. Its canonical well-foundedness sentence is provable at ceiling $n$ exactly when $n\geq k+1$. This proves strict growth from $Z_2$ onward and gives a specified sentence forcing each next finite level. The history order of this rooted game strictly exceeds $\alpha_k$; the rank of the game tree itself is $\alpha_k$.

**Limit.** One primitive-recursive comparison, with no final point above all the grades, has order type exactly $\alpha_\omega$. Each finite prefix of its grade blocks has a presentation with a checked proof at a stated finite ceiling. The whole comparison has no accepted canonical well-foundedness proof in $Z_\omega$. Choosing a grade and then a width in the clock game also has rank exactly $\alpha_\omega$.

## Relation to standard examples

The arrow-only restriction, which still permits higher simple types, has a separate ε₀ analysis. The paper proof uses a uniform first-order transfinite-induction convention; the Lean files check the restricted operational rules and an embedding of standard ε₀ notation cuts. A separate certified source upper computes a guard from a fresh-predicate induction certificate and, under a stated arithmetic edge-coverage hypothesis, gives decreasing clock labels. The effective replay construction and the converse PA proofs for fixed blocks remain part of the paper calibration. Separately, the [checked PA(P) spectrum](pa-vector-interval/README.md) gives exactly the types [ω, ε₀) for strict primitive-recursive orders on all of ℕ with a standard-agreeing arithmetic formula and a finite fresh-predicate TI proof. It constructs a comparator and certificate from any infinite CNF below ε₀. Its upper direction uses classical label minimization, not a procedure to recover exact rank from a proof. The Goodstein client illustrates a standard ordinal descent on those codes. It does not assert that PA proves uniform Goodstein termination.

At $Z_2$ the native proof of the grade-zero calibration uses no BMS. A separate compatibility package imports Goucher's published BMS well-order theorem to prove the closed-source and evaluator-arrival propositions of a two-sorted normalization interface. Those propositions concern the Book evaluator, not the native ordinal checker. Neither the BMS adapter nor Mathlib is needed for the native core. The package does not identify individual BMS and native moves or equate the two published conventions for well-order presentations.

The result is an external calibration of the specified stock presentations. It is not an exact calibration of all subsystems of $Z_2$, a reversal over RCA₀, an algorithm computing the rank of an arbitrary tree, or a claim of proof-search efficiency.

## Background

- Gerhard Gentzen, [*Die Widerspruchsfreiheit der reinen Zahlentheorie*](https://doi.org/10.1007/BF01565428), *Mathematische Annalen* 112 (1936), 493–565, for the classical ε₀ analysis of first-order arithmetic.
- Michael Rathjen, [*Goodstein revisited*](https://arxiv.org/abs/1405.4484), for hereditary base change, ordinal descent, and the distinctions among the termination statements.
- Rachel Hunter, [*Well-Orderedness of the Bashicu Matrix System*](https://arxiv.org/abs/2307.04606v3), for the well-ordering argument underlying the BM4 comparison.
- Henry Towsner, [*Proofs that Modify Proofs*](https://arxiv.org/abs/2403.17922), for a different approach to analysis of full second-order arithmetic.
- Adam P. Goucher, [*The proof-theoretic ordinal of Z₂ and the Bashicu matrix system*](https://github.com/apgoucher/z2_eq_bm4/tree/9bd7bb00bf9f6f191be45704c38b9f019278765c), for the published BMS route. The optional compatibility replay uses his literal `bm4WellOrdered` at that revision. It is an imported, checked theorem there, not an assumption of the native proof.

Mira directed the research. OpenAI GPT-6.3 Astra contributed proof construction, Lean implementation, and internal cross-checks of the higher-order calibration. Earlier OpenAI GPT-6.2 Astra work and Gemini-assisted Lean work contributed to the source and runtime development. This is a research release; external expert or referee acceptance is not asserted.
