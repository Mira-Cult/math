# Laver Algebras and the Limits of Finite Representation

**From Left Distributivity to Arithmetic Reflection and Rank-into-Rank Embeddings**

Mira · December 2026 · Collected research edition

What can a finite algebra remember about an infinite elementary embedding?
These 29 papers explore ordinary Laver tables, intrinsic rank and period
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
| 2. [Free Left-Distributive Subalgebras of the Classical Laver Inverse Limit](articles/free-ld.pdf) ([TeX](articles/free-ld.tex)) | Exact equivalence between ordinary generator-period unboundedness and native coherent free subalgebras of rank one, two, or continuum. [Supporting Lean and finite verification](../free-ld/README.md). |
| 3. [Elementary Left Translations in the Canonical Extension of the Free LD Algebra](articles/c1.pdf) ([TeX](articles/c1.tex)) | Elementary left translations and transitive automorphism group of the exact canonical algebra C₁ in ZFC, by cofinal factorization; fair-schedule classification and canonical many-generator extensions; ZFC existential equivalence of all nonmonogenic free LD algebras. The rank-one versus rank-two case of Question 66 remains open. [Lean artifact and mathematical guide](../c1/README.md). |
| 4. [Threshold Comparison and First Births in Laver Tables](articles/threshold.pdf) ([TeX](articles/threshold.tex)) | Numerical threshold comparison and first births under the stated trace and period hypotheses. [Threshold guide](../threshold/README.md) and [earlier birth results](../births/README.md). |
| 5. [Exact Period Bounds and Adversarial Growth in Ordinary Laver Tables](articles/period-geometry.pdf) ([TeX](articles/period-geometry.tex)) | Unconditional fixed-label stabilization and exact square bounds, plus an adversarial waiting obstruction. Conventional proofs, with finite checks supporting the recurrence. No decision of ordinary LT. |
| 6. [Finite Weak Laver Tables and the Obstruction to Uniform Period Growth](articles/weak-laver-frontier.pdf) ([TeX](articles/weak-laver-frontier.tex)) | Finite nonordinary profiles and their exact bounded extensions through the stated widths. The infinite coherent-extension question remains open. The paper describes the finite construction and tests; no independent executable replay package for this revised chapter is included here. |
| 7. [Invariant Means and Period Growth in Laver Tables](articles/invariant-means.pdf) ([TeX](articles/invariant-means.tex)) | An invariant probability criterion equivalent to ordinary LT; finite-table invariant means and atomless measure on the monogenic term algebra. |
| **II. Ordinal clocks and algebraic computation** | |
| 8. [Native Ordinal Clocks and Controlled Descent in Laver Tables](articles/native-clocks.pdf) ([TeX](articles/native-clocks.tex)) | Native finite-colour term orders and relative-PR controlled termination; specialized paper-level arguments under LT. [Supporting finite-controller and majorant Lean guide](../native-clocks/README.md). |
| 9. [Controlled Descent in Hereditarily Finite Extensions of Laver Algebras](articles/hf.pdf) ([TeX](articles/hf.tex)) | Three hereditary descriptor ordinal invariants and relative-PR comparisons, with their stated grammar and control. [Supporting formalization](../hf/README.md). |
| 10. [An Algebraic Ordinal Analysis of Finite-Order Arithmetic](articles/algebraic-ordinal-analysis.pdf) ([TeX](articles/algebraic-ordinal-analysis.tex)) | Intrinsic marker-address quotient, exact finite-grade calibration by direct source compilation and same-sort reducibility, literal PR comparison and local object-PRA descent, plus a distinct calibrated paid-order contradiction trajectory from the original source. The generic paid bridge is kernel-checked; fresh replay of the full historical instantiation and shorter upper is separate. [Public algebraic formalization and guide](../../arithmetic-clock-calibration/algebraic-ordinal-analysis/README.md). |
| 11. [Finite Laver-Table Realizations of Higher-Order Normalization and Arithmetic Reflection](articles/typed-normalization.pdf) ([TeX](articles/typed-normalization.tex)) | Typed forests with actual numerical receipts, paper-level reflection comparisons and proof sketches. The simple-type floor comparison is a proof sketch; a complete arithmetic proof-template artifact is not supplied in this volume. |
| 12. [Canonical Laver Growth and Conditional Reflection Progressions](articles/canonical-growth.pdf) ([TeX](articles/canonical-growth.tex)) | Original finite ancestry and priority architectures; conditional reflection and delayed-growth obstructions. Actual paid first own-source birth by saturating old interactions, stretching the target and retaining a restricted high reserve with exact mixed closure and projection. Full multi-role deterministic liveness remains open. |
| **III. Logical observation and its obstructions** | |
| 13. [Local Truth, Countable Closure, and Higher Comprehension in Coherent Observation Systems](articles/observation-calibrations.pdf) ([TeX](articles/observation-calibrations.tex)) | Local truth and prerequisite-closure comparisons with ATR₀ and Π¹₁-CA₀, plus the higher-language restrictions in the pullback result. Conventional proof. |
| 14. [A Contraction Obstruction to Uniform Relational Transport by Laver Rows](articles/q1.pdf) ([TeX](articles/q1.tex)) | Negative result for the specified uniform transport grammar, not for arbitrary relational recruitment. [Earlier public guide](../q1/README.md). |
| 15. [Critical-Orbit Success and the Bounded Wholeness Axiom](articles/wa0.pdf) ([TeX](articles/wa0.tex)) | Relative model separation under the stated model-existence hypothesis. [Earlier public guide](../wa0/README.md). |
| **IV. Rank embeddings as relational structures** | |
| 16. [Graph Embeddings at the Rank-into-Rank Boundary: Support and Quantifier Depth](articles/graph-bank.pdf) ([TeX](articles/graph-bank.tex)) | Graph representations and fixed-depth comparison; ordinary finite tables are not asserted to have the same strength. [Graph guide](../graph-bank/README.md) and [finite-depth guide](../finite-depth/README.md). |
| 17. [Rank-into-Rank Embeddings as Relation-Matrix Constraints](articles/matrix-rank-embeddings.pdf) ([TeX](articles/matrix-rank-embeddings.tex)) | Full matrix algebra, preservation of solvability and alternating games, plus the admitted-matrix ordinal quotient. Conventional set-theoretic proofs. |
| 18. [Coherent Towers of Rank Embeddings](articles/coherent-towers.pdf) ([TeX](articles/coherent-towers.tex)) | Next-face application and coherent rank towers, bounded reflection and a one-supercompact relative upper construction for the stated whole-tower theory. |
| 19. [Graph Algebras and Numerical Separation Beyond I0](articles/higher-graph-algebra.pdf) ([TeX](articles/higher-graph-algebra.tex)) | Recognized graph algebra, genuine-actor numerical classifier, support quotient and canonical next-lift banks. Strict full-axiom reflection at each finite stage and reflection of the recursive finite union in one model at the marked ω stage. With the local Θ-bound and genuine verifier, additionally reflects λ⁺ iterations of the entire intrinsic E operator. Explicit full-receipt and surviving-actor hypotheses; no autonomous finite-table recurrence. |
| 20. [Pointed Matrix Constraints and an Endogenous Type-Omission Hierarchy](articles/pointed.pdf) ([TeX](articles/pointed.tex)) | Exact seed and type-omission conditions in their stated models. Conventional conditional results. |
| 21. [Deferred Matrix Frontiers and Arithmetic Reflection Through Rank-into-Rank Axioms](articles/deferred-matrix-reflection.pdf) ([TeX](articles/deferred-matrix-reflection.tex)) | Conditional numerical realization criterion. The frozen checker and uniformly verified syntax/witness obligations remain to be completed. |
| **V. Sharps, measures and reflection** | |
| 22. [Tied Sharp Banks and a Relative Reflection Hierarchy Beyond I0](articles/tied-sharp-banks.pdf) ([TeX](articles/tied-sharp-banks.tex)) | Prescribed-length canonical histories and conditional reflection via models. |
| 23. [Endogenous Sharp Promotion and Reflection at Rank-into-Rank Heights](articles/endogenous-sharp-promotion.pdf) ([TeX](articles/endogenous-sharp-promotion.tex)) | Intrinsic prewellorder horizons, pullback and witness-alphabet bound. The independent own-Θ genuine-sharp recursion induces a monotone operator on eligible named constructible degrees; strict Θ jumps at every limit and strict order preservation for comparable unequal input horizons; marked first promotion reflects the entire finite joined-sharp union and a canonical λ⁺-long ordinary-sharp history. Separate finite and ω reflection ladder; moving-generator covariance requires an actual surviving upper actor. |
| 24. [Constructibility Degrees of Endogenous Sharp Promotion](articles/sharp-degree-algebra.pdf) ([TeX](articles/sharp-degree-algebra.tex)) | Degree and join comparisons, with generic examples distinguished from surviving elementary actors. |
| 25. [Compatible Measure Promotion and Critical-Point Clocks above I0-Sharp](articles/compatible-measure-promotion.pdf) ([TeX](articles/compatible-measure-promotion.tex)) | Conditional compatible measures and the critical boundary of the extension factor; extension existence is a hypothesis. |
| 26. [Fine Measures Beyond a Low-Named Constructible Universe](articles/fine-measure-boundary.pdf) ([TeX](articles/fine-measure-boundary.tex)) | Old-seed forcing obstruction, regular-rank construction from a measurable, linked-cell preservation, and genuine-sharp moving-carrier fine measures on old algebras. No construction of a singular full-carrier measure retaining I0. |
| 27. [The Analytic Boundary of Finite Normal-Measure Towers](articles/descriptive-masks.pdf) ([TeX](articles/descriptive-masks.tex)) | Exact ambient λ-analytic characterization of the finite-coordinate grammar and diagonal; relative representation uses Cramer's partial-domain convention, full low carrier, and the specified normal scales >λ (with empty word allowed). The λ⁺ alphabet is an ambient bound, not a relative attained selector. |
| 28. [Compactness and Invariant Probability at I0](articles/i0-compactness.pdf) ([TeX](articles/i0-compactness.tex)) | Local-to-global coloring obstructions, invariant atomless probability and the prepared regular-model fine-measure comparison. |
| 29. [A Reflection Hierarchy of Laver-Inspired Large Cardinal Axioms](articles/reflection-flagship.pdf) ([TeX](articles/reflection-flagship.tex)) | Canonical sharp histories, transported relative transitive models, four-stage reflection and the I0-sharp to I0-plus comparison; relates the new intrinsic and graph-lift ladders, including the local-bound λ⁺ comparison, without identifying their exact positions. No consistency assertion or numerical finite-table realization of the entire hierarchy. |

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
