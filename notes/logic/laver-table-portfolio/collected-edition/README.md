# Laver Algebras and the Limits of Finite Representation

**From Left Distributivity to Arithmetic Reflection and Rank-into-Rank Embeddings**

Mira · December 2026 · Collected research edition

What can a finite algebra remember about an infinite elementary embedding?
These 24 papers explore ordinary Laver tables, intrinsic rank and period
bounds, controlled descent and proof theory, and higher relation and measure
structures. A common theme is the difference between storing a witness,
generating a witness, and proving that a witness exists.

- [Read the collected volume (PDF)](volume.pdf)
- [Editable LaTeX edition](volume.tex) — individual article sources below
- [Build and link verification](build.py)
- [Reusable Lean finite Laver table library](../../../../lean/laver-tools/README.md): checked finite table construction, projection and period laws; the stronger paper-specific results have their own proofs.
- [Reusable Lean library for rank embeddings, measures and period bounds](../../../../lean/laver-embedding-periods/README.md): the explicit ambient numerical implication under the stated rank and measure hypotheses, not a formalization of the graph-bank or promoted-measure classifications.

This is the thematic collected edition; each contribution remains an
independent manuscript. The central open question is a natural deterministic
finite-algebra growth mechanism with a calibrated arithmetic reflection
principle. The related semantic characterizations and relative reflection
theorems are not an assertion that this problem has been solved.

## Contents and scope

The five parts contain introductory essays, interludes between parts and a
closing research-problems appendix. Each title links to the standalone PDF. The adjacent TeX link gives the
editable source; the collected PDF contains every article in sequence.

| Paper | Result and scope |
|---|---|
| **I. Ordinary Laver algebra** | |
| 1. [Full Second-Order Arithmetic in the Ordinary Laver Inverse Limit](articles/biarithmetic.pdf) ([TeX](articles/biarithmetic.tex)) | Parameter-free bi-interpretability of the full standard structures, not arbitrary Henkin models. [Proof guide and supporting Lean lemma](../biarithmetic/README.md). |
| 2. [Free Left-Distributive Subalgebras of the Classical Laver Inverse Limit](articles/free-ld.pdf) ([TeX](articles/free-ld.tex)) | Separated coherent free families assuming ordinary generator-period unboundedness. [Supporting Lean and finite verification](../free-ld/README.md). |
| 3. [Elementary Left Translations in the Canonical Extension of the Free LD Algebra](articles/c1.pdf) ([TeX](articles/c1.tex)) | Canonical interpolation, elementarity and scheduled extension; distinct hypotheses for the general extension. [Lean artifact and mathematical guide](../c1/README.md). |
| 4. [Threshold Comparison and First Births in Laver Tables](articles/threshold.pdf) ([TeX](articles/threshold.tex)) | Numerical threshold comparison and first births under the stated trace and period hypotheses. [Threshold guide](../threshold/README.md) and [earlier birth results](../births/README.md). |
| 5. [Exact Period Bounds and Adversarial Growth in Ordinary Laver Tables](articles/period-geometry.pdf) ([TeX](articles/period-geometry.tex)) | Unconditional fixed-label stabilization and exact square bounds, plus an adversarial waiting obstruction. Conventional proofs, with finite checks supporting the recurrence. No decision of ordinary LT. |
| 6. [Finite Weak Laver Tables and the Obstruction to Uniform Period Growth](articles/weak-laver-frontier.pdf) ([TeX](articles/weak-laver-frontier.tex)) | Finite nonordinary profiles and their exact bounded extensions through the stated widths. The infinite coherent-extension question remains open. The paper describes the finite construction and tests; no independent executable replay package for this revised chapter is included here. |
| **II. Ordinal clocks and algebraic computation** | |
| 7. [Native Ordinal Clocks and Controlled Descent in Laver Tables](articles/native-clocks.pdf) ([TeX](articles/native-clocks.tex)) | Native finite-colour term orders and relative-PR controlled termination; specialized paper-level arguments under LT. [Supporting finite-controller and majorant Lean guide](../native-clocks/README.md). |
| 8. [Controlled Descent in Hereditarily Finite Extensions of Laver Algebras](articles/hf.pdf) ([TeX](articles/hf.tex)) | Three hereditary descriptor ordinal invariants and relative-PR comparisons, with their stated grammar and control. [Supporting formalization](../hf/README.md). |
| 9. [An Algebraic Ordinal Analysis of Finite-Order Arithmetic](articles/algebraic-ordinal-analysis.pdf) ([TeX](articles/algebraic-ordinal-analysis.tex)) | Intrinsic quotient order and conditional arithmetic calibration, with a separate three-premise arithmetic interface. [Public algebraic formalization and guide](../../arithmetic-clock-calibration/algebraic-ordinal-analysis/README.md). |
| 10. [Finite Laver-Table Realizations of Higher-Order Normalization and Arithmetic Reflection](articles/typed-normalization.pdf) ([TeX](articles/typed-normalization.tex)) | Typed forests with actual numerical receipts, paper-level reflection comparisons and proof sketches. The simple-type floor comparison is a proof sketch; a complete arithmetic proof-template artifact is not supplied in this volume. |
| **III. Logical observation and its obstructions** | |
| 11. [Local Truth, Countable Closure, and Higher Comprehension in Coherent Observation Systems](articles/observation-calibrations.pdf) ([TeX](articles/observation-calibrations.tex)) | Local truth and prerequisite-closure comparisons with ATR₀ and Π¹₁-CA₀, plus the higher-language restrictions in the pullback result. Conventional proof. |
| 12. [A Contraction Obstruction to Uniform Relational Transport by Laver Rows](articles/q1.pdf) ([TeX](articles/q1.tex)) | Negative result for the specified uniform transport grammar, not for arbitrary relational recruitment. [Earlier public guide](../q1/README.md). |
| 13. [Critical-Orbit Success and the Bounded Wholeness Axiom](articles/wa0.pdf) ([TeX](articles/wa0.tex)) | Relative model separation under the stated model-existence hypothesis. [Earlier public guide](../wa0/README.md). |
| **IV. Rank embeddings as relational structures** | |
| 14. [Graph Embeddings at the Rank-into-Rank Boundary: Support and Quantifier Depth](articles/graph-bank.pdf) ([TeX](articles/graph-bank.tex)) | Graph representations and fixed-depth comparison; ordinary finite tables are not asserted to have the same strength. [Graph guide](../graph-bank/README.md) and [finite-depth guide](../finite-depth/README.md). |
| 15. [Rank-into-Rank Embeddings as Relation-Matrix Constraints](articles/matrix-rank-embeddings.pdf) ([TeX](articles/matrix-rank-embeddings.tex)) | Full matrix algebra, preservation of solvability and alternating games, plus the admitted-matrix ordinal quotient. Conventional set-theoretic proofs. |
| 16. [Pointed Matrix Constraints and an Endogenous Type-Omission Hierarchy](articles/pointed.pdf) ([TeX](articles/pointed.tex)) | Exact seed and type-omission conditions in their stated models. Conventional conditional results. |
| 17. [Deferred Matrix Frontiers and Arithmetic Reflection Through Rank-into-Rank Axioms](articles/deferred-matrix-reflection.pdf) ([TeX](articles/deferred-matrix-reflection.tex)) | Conditional numerical realization criterion. The frozen checker and uniformly verified syntax/witness obligations remain to be completed. |
| **V. Sharps, measures and reflection** | |
| 18. [Tied Sharp Banks and a Relative Reflection Hierarchy Beyond I0](articles/tied-sharp-banks.pdf) ([TeX](articles/tied-sharp-banks.tex)) | Prescribed-length canonical histories and conditional reflection via models. |
| 19. [Endogenous Sharp Promotion and Reflection at Rank-into-Rank Heights](articles/endogenous-sharp-promotion.pdf) ([TeX](articles/endogenous-sharp-promotion.tex)) | Intrinsic prewellorder horizons, pullback, and reflection from survival of the promoted embedding. |
| 20. [Constructibility Degrees of Endogenous Sharp Promotion](articles/sharp-degree-algebra.pdf) ([TeX](articles/sharp-degree-algebra.tex)) | Degree and join comparisons, with generic examples distinguished from surviving elementary actors. |
| 21. [Compatible Measure Promotion and Critical-Point Clocks above I0-Sharp](articles/compatible-measure-promotion.pdf) ([TeX](articles/compatible-measure-promotion.tex)) | Conditional compatible measures and the critical boundary of the extension factor; extension existence is a hypothesis. |
| 22. [Fine Measures Beyond a Low-Named Constructible Universe](articles/fine-measure-boundary.pdf) ([TeX](articles/fine-measure-boundary.tex)) | Old-seed forcing obstruction, regular-rank construction from a measurable, and linked-cell preservation. No construction of a singular full-carrier measure retaining I0. |
| 23. [The Analytic Boundary of Finite Normal-Measure Towers](articles/descriptive-masks.pdf) ([TeX](articles/descriptive-masks.tex)) | Exact ambient λ-analytic characterization of the finite-coordinate grammar and diagonal; relative representation uses Cramer's partial-domain convention, full low carrier, and the specified normal scales >λ (with empty word allowed). The λ⁺ alphabet is an ambient bound, not a relative attained selector. |
| 24. [A Reflection Hierarchy of Laver-Inspired Large Cardinal Axioms](articles/reflection-flagship.pdf) ([TeX](articles/reflection-flagship.tex)) | Canonical sharp histories and comparisons with large-cardinal hypotheses, via relative transitive models. No consistency assertion or numerical finite-table realization of the entire hierarchy. |

## Reading and evidence

The linked earlier guides preserve their exact theorem and verification scope.
The collected edition contains the revised manuscripts themselves; the
older artifact is not automatically a formal proof of every revision.
For the set-theoretic papers the proofs are in the manuscripts, subject
to their stated semantic inputs. For the conditional arithmetic
constructions the stated remaining interfaces are part of the result.
Finite computations, conventional proofs, formalizations and conditional
criteria should not be conflated.

The original article titles and author bylines are preserved. Public
reader guides are linked only where an associated artifact exists.
Companion papers in the volume are cited as such. The mathematical
claims and individual article theorem numbering remain independent of
the volume's reading order.

No external referee acceptance or complete priority audit is claimed.
The volume includes additional primary citations where the earlier
literature provides inputs to the period and measure canonization
arguments. It is a public research reading edition, not a submission
to a journal. Original writing is CC BY 4.0 under the repository
[license](../../../../LICENSE.md).
