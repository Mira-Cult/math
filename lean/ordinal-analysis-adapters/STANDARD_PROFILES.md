# Standard-system interface profiles

A theory can have several analyses and several notations. The following
are concrete classical benchmark interfaces, not interchangeable
assertions of proof-theoretic calibration. The [seven dimensions](ANALYSIS_INTERFACES.md)
describe the goals; the [full matrix](GRANULAR_MATRIX.md) gives exact
capability evidence.

| System or benchmark | Checked notation interface | Checked reduction/application scope |
|---|---|---|
| PRA | [Literal quantifier-free judgment presentation](pra-436/README.md) | Exact arbitrary-model soundness and completeness, including standard model soundness; no numerical printer claim |
| PA | [ε₀ CNF, literal PR decision](pa-436/OrdinalAnalysisAdaptersPA436/EpsilonZero.lean); [exact ordinary-ordinal interval, operations and fundamental sequences](pa-mathlib-436/README.md) | [Existence of cut-free infinitary reductions and Π₂ witness bounds](pa-436/OrdinalAnalysisAdaptersPA436/ProofTheory.lean); [actual Hilbert checker and numerical codecs](pa-436/README.md) |
| ACA₀ | [Distinct ε₀ CNF profile](pa-436/OrdinalAnalysisAdaptersPA436/EpsilonZero.lean); [exact interval and fundamental sequences](pa-mathlib-436/README.md) | [Literal arithmetic-comprehension Hilbert checker and coded-model soundness](aca0-436/README.md); theory-specific ordinal proof transfer is separate |
| RCA₀, WKL₀ | [ω^ω CNF, literal PR decision](pa-436/OrdinalAnalysisAdaptersPA436/Cutoffs.lean); [exact interval and fundamental sequences](pa-mathlib-436/README.md) | [Actual Σ⁰₁-induction, Δ⁰₁-comprehension and WKL-specific source checkers and coded-model soundness](rca0-wkl0-436/README.md); ordinal proof transfer remains separate |
| Independent ω^ω benchmark | [Prime-product presentation on all natural numbers](reading-436/README.md) | Verified comparison code and order type; no named object-theory calibration claim |
| Finite first-order induction fragments | [Uniform finite ω-tower cutoff family](pa-436/OrdinalAnalysisAdaptersPA436/Cutoffs.lean) with [exact interval isomorphisms](pa-mathlib-436/README.md) | Cutoff benchmarks, not a blanket proof compiler |
| ATR₀ | [Full Γ₀ finite Veblen notation](veblen-436/README.md), exact ordinal interval plus literal PR decision | [Actual ATR₀ recursion axiom checker and coded-model soundness](analytical-436/README.md); ordinal proof transfer remains separate |
| Π¹₁-CA₀ | [Conventional finite-index Buchholz benchmark](buchholz-mathlib-436/README.md) | [Actual Π¹₁-comprehension source checker with arithmetic induction and coded-model soundness](analytical-436/README.md); ordinal proof transfer remains separate. |
| Conventional finite-index Buchholz cuts and countable union | [Uniform effective cut and union profiles](parameter-free-readers-436/README.md) | [Actual finite row proof/reader and cut code](../parameter-free-readers/README.md); countable notation, PR comparison, cofinal limit sequences; [first fresh cutoff equals ε₀; finite-cut union equals the independently defined full-alphabet ψ₀(Ωω)](buchholz-mathlib-436/README.md); [the paper’s U least-collapse ordinal is exactly that same ψ value](buchholz-mathlib-436/OrdinalAnalysisAdaptersBuchholzMathlib436/UBoundary.lean). Not a full Π¹₁-CA₀ or finite-ID analysis |
| Π¹₁-CA + BI | [Textbook Buchholz reduction relation](buchholz-proof-theory-436/README.md), well-founded on actual finite terms | Actual Hilbert source embedding, cut-free derivation, positive collapse and Π⁰₂ witness bounds; separate from Π¹₁-CA₀ |
| KP with infinity (BH benchmark) | [Independent ordinary ψ semantics, exact interval, PR comparison, cofinal sequences](buchholz-mathlib-436/README.md) | Conventional BH benchmark; not a new literal KP proof-calculus or strength calibration theorem |
| Zₖ, Zω | [Graded clock, native algebra, collapsing profiles](README.md) | Distinct explicit source-proof, rank and weak-base results |

The standard set to extend includes PRA, the induction fragments, the
Big Five, finite iterated inductive definitions and the classical
admissible-set systems (KP, KPi, KPM). Missing formal interfaces do not
imply that the classical mathematics is unknown. A strength or
calibration statement is credited only at its actual established scope;
a host notation for an ordinal is not a proof of calibration of a theory.

The [Goodstein application profile](goodstein-mathlib-436/README.md) applies the PA notation to actual hereditary descent and exact Hardy inequalities; its model and diagonal theorems live at separately stated scopes.
