# Laver Algebras and the Limits of Finite Representation

**From Left Distributivity to Arithmetic Reflection and Rank-into-Rank Embeddings**

Mira · December 2026 · Collected research edition

What can a finite algebra remember about an infinite elementary embedding?
These 33 papers explore ordinary Laver tables, intrinsic rank and period
bounds, controlled descent and proof theory, and higher relation and measure
structures. A common theme is the difference between storing a witness,
generating a witness, and proving that a witness exists.

- [Collected volume (PDF)](volume.pdf) — select **Download raw file**, then open it in a PDF reader to use the clickable contents and bookmarks. [GitHub's PDF preview ignores links inside PDFs](https://docs.github.com/en/repositories/working-with-files/using-files/working-with-non-code-files#rendering-pdf-documents).
- [Browse all papers in the browser](#contents-and-scope)
- [Editable LaTeX edition](volume.tex) — individual article sources below
- [Build and link verification](build.py)
- [Reusable Lean finite Laver table library](../../../../lean/laver-tools/README.md): checked finite table construction, projection and period laws; the stronger paper-specific results have their own proofs.
- [Reusable Lean library for rank embeddings, measures and period bounds](../../../../lean/laver-embedding-periods/README.md): the explicit ambient numerical implication under the stated rank and measure hypotheses, not a formalization of the graph-bank or promoted-measure classifications.

This is the thematic collected edition; each contribution remains an
independent manuscript. The finite-algebra clock and word-equation papers give exact
consistency/reflection calibrations and numerical growth comparisons.
The central open structural question is whether a simpler intrinsic law,
rather than theory-specific equational or witness constraints, yields the
same strength in ordinary Laver-style tables.

## Latest revision

Compared with the [previous 576-page edition](https://github.com/Mira-Cult/math/blob/8197891326ca195df1b8b4ab17de08d7168af9a0/notes/logic/laver-table-portfolio/collected-edition/volume.pdf), this version updates [An Algebraic Ordinal Analysis of Finite-Order Arithmetic](articles/algebraic-ordinal-analysis.pdf) ([TeX](articles/algebraic-ordinal-analysis.tex); volume pp. 165–183) to account for the newly checked independent finite-kind upper proof and original intrinsic contradiction descent. The other 32 standalone articles and their volume page ranges are unchanged. The [formalization guide](../../arithmetic-clock-calibration/algebraic-ordinal-analysis/README.md) gives the exact source and replay scope.

## Contents and scope

The five parts contain introductory essays, interludes between parts and a
closing research-problems appendix. Each title links to the standalone PDF. The adjacent TeX link gives the
editable source; the collected PDF contains every article in sequence.

| Paper | Result and scope |
|---|---|
| **I. Ordinary Laver algebra** | |
| 1. [Full Second-Order Arithmetic in the Ordinary Laver Inverse Limit](articles/biarithmetic.pdf) ([TeX](articles/biarithmetic.tex)) | Parameter-free bi-interpretability of the full standard structures, not arbitrary Henkin models. [Proof guide and supporting Lean lemma](../biarithmetic/README.md). |
| 2. [Free Left-Distributive Subalgebras of the Classical Laver Inverse Limit](articles/free-ld.pdf) ([TeX](articles/free-ld.tex)) | Exact equivalence between ordinary generator-period unboundedness and native coherent free subalgebras of rank one, two, or continuum; injective endomorphisms of the raw coherent limit and their relation to period unboundedness. [Supporting Lean and finite verification](../free-ld/README.md). |
| 3. [Elementary Left Translations in the Canonical Extension of the Free LD Algebra](articles/c1.pdf) ([TeX](articles/c1.tex)) | Elementary left translations and transitive automorphism group of the exact canonical algebra C₁ in ZFC, by cofinal factorization; fair-schedule classification and canonical many-generator extensions; ZFC existential equivalence of all nonmonogenic free LD algebras. The rank-one versus rank-two case of Question 66 remains open. [Lean artifact and mathematical guide](../c1/README.md). |
| 4. [Threshold Comparison and First Births in Laver Tables](articles/threshold.pdf) ([TeX](articles/threshold.tex)) | Numerical threshold comparison and first births under the stated trace and period hypotheses. [Threshold guide](../threshold/README.md) and [earlier birth results](../births/README.md). |
| 5. [Exact Period Bounds and Adversarial Growth in Ordinary Laver Tables](articles/period-geometry.pdf) ([TeX](articles/period-geometry.tex)) | Unconditional fixed-label stabilization, exact square bounds and the adversarial waiting obstruction. Maximal ordinary bit-deposit embeddings admit extraction retractions for every fixed-left action; all positive fixed-left equation systems reflect. |
| 6. [Finite Weak Laver Tables and the Obstruction to Uniform Period Growth](articles/weak-laver-frontier.pdf) ([TeX](articles/weak-laver-frontier.tex)) | Finite nonordinary profiles and their exact bounded extensions through the stated widths. The infinite coherent-extension question remains open. The paper describes the finite construction and tests; no independent executable replay package for this revised chapter is included here. |
| 7. [Invariant Means and Period Growth in Laver Tables](articles/invariant-means.pdf) ([TeX](articles/invariant-means.tex)) | An invariant probability criterion equivalent to ordinary LT; finite-table invariant means and atomless measure on the monogenic term algebra. |
| **II. Ordinal clocks and algebraic computation** | |
| 8. [Square Roots and Ordinal Clocks in Laver Algebras](articles/square-root-clocks.pdf) ([TeX](articles/square-root-clocks.tex)) | Ordinary LT is equivalent to eventual disappearance of the distinguished unique square roots and to the square set being nowhere dense in the inverse limit. Under LT the disappearance clock has no eventual primitive-recursive majorant. In an accepted embedding-graph bank, transfinite squaring has exact height λ with genuine tower-fixing actors' root rank equal to their critical point. Under I1 the actual embedding-root trees have this rank even with simultaneous fixed rosters of size below the critical point, and repeated root-rank pruning gives exact critical-point survival. |
| 9. [Native Ordinal Clocks and Controlled Descent in Laver Tables](articles/native-clocks.pdf) ([TeX](articles/native-clocks.tex)) | Native finite-colour term orders, relative-PR controlled termination, principal-right-ideal releases iterating uniform arithmetic reflection above LT, exact marked-congruence countdown, rank-three image reflection bounds, and pure Veblen versus additive notation orders. [Supporting finite-controller and majorant Lean guide](../native-clocks/README.md). |
| 10. [Controlled Descent in Hereditarily Finite Extensions of Laver Algebras](articles/hf.pdf) ([TeX](articles/hf.tex)) | Three hereditary descriptor ordinal invariants and relative-PR comparisons, with their stated grammar and control. [Supporting formalization](../hf/README.md). |
| 11. [An Algebraic Ordinal Analysis of Finite-Order Arithmetic](articles/algebraic-ordinal-analysis.pdf) ([TeX](articles/algebraic-ordinal-analysis.tex)) | Intrinsic marker-address quotient, exact finite-grade calibration by direct source compilation and checked same-sort proof existence for the raw typed grammar, literal PR comparison and local object-PRA descent, and a second intrinsic physical graph chart carrying an original-source rootless PRA contradiction trajectory. A separate paid-order trajectory is retained for comparison. [Public algebraic formalization and guide](../../arithmetic-clock-calibration/algebraic-ordinal-analysis/README.md). |
| 12. [Finite Laver-Table Realizations of Higher-Order Normalization and Arithmetic Reflection](articles/typed-normalization.pdf) ([TeX](articles/typed-normalization.tex)) | Typed forests with actual numerical receipts and exact proof-theoretic reflection comparisons. The simple-type floor uses the combinatory System T grammar and the Dialectica proof. |
| 13. [Canonical Laver Growth: Finite Constructions and Obstructions](articles/canonical-growth.pdf) ([TeX](articles/canonical-growth.tex)) | Exact greatest finite extension and marked ancestry; delayed-growth obstructions and repair-stall classification. Actual paid finite milestones, including further domain and precursor progress; deterministic local repair, finite marked-Hu transport from a successful fully qualified repair, with all checkpoints paid in the same bank, and an inclusive virtual scaled-row solver. Uniform successful termination remains open. |
| 14. [A Busy Beaver Function for Laver Equations](articles/laver-equation-busy-beaver.pdf) ([TeX](articles/laver-equation-busy-beaver.tex)) | Arithmetic expressivity of affine-selector equations, finite-table threshold approximations, certified bounds and stabilization of semantic Busy Beaver values. [Exact initial-value replay](articles/laver-equation-busy-beaver-replay.py). |
| 15. [Finite Algebraic Clocks for Large-Cardinal Reflection](articles/finite-algebra-clocks.pdf) ([TeX](articles/finite-algebra-clocks.tex)) | Fixed equational table growth and exact consistency, critical-cut receivers, actual standard-witness reflection clocks for I3 through I0, a single ordinary application equation for arithmetic multiplication plus one, and adaptive physical-height domination. |
| **III. Logical observation and its obstructions** | |
| 16. [Local Truth, Countable Closure, and Higher Comprehension in Coherent Observation Systems](articles/observation-calibrations.pdf) ([TeX](articles/observation-calibrations.tex)) | Local truth and prerequisite-closure comparisons with ATR₀ and Π¹₁-CA₀, plus the higher-language restrictions in the pullback result. Conventional proof. |
| 17. [A Contraction Obstruction to Uniform Relational Transport by Laver Rows](articles/q1.pdf) ([TeX](articles/q1.tex)) | Negative result for the specified uniform transport grammar, not for arbitrary relational recruitment. [Earlier public guide](../q1/README.md). |
| 18. [Critical-Orbit Success and the Bounded Wholeness Axiom](articles/wa0.pdf) ([TeX](articles/wa0.tex)) | Relative model separation under the stated model-existence hypothesis. [Earlier public guide](../wa0/README.md). |
| **IV. Rank embeddings as relational structures** | |
| 19. [Graph Embeddings at the Rank-into-Rank Boundary: Support and Quantifier Depth](articles/graph-bank.pdf) ([TeX](articles/graph-bank.tex)) | Graph representations and fixed-depth comparison; ordinary finite tables are not asserted to have the same strength. [Graph guide](../graph-bank/README.md) and [finite-depth guide](../finite-depth/README.md). |
| 20. [Rank-into-Rank Embeddings as Relation-Matrix Constraints](articles/matrix-rank-embeddings.pdf) ([TeX](articles/matrix-rank-embeddings.tex)) | Full matrix and reduced composition signatures, admitted-matrix ordinal quotient, sparse cofinal seed enclosure recovering rank elementarity with optimal family size, exact countable positive-thread I2 extension, and the closed-incidence compactness obstruction. |
| 21. [Correlated Square Roots and a Rank-into-Rank Reflection Hierarchy](articles/correlated-root-hierarchy.pdf) ([TeX](articles/correlated-root-hierarchy.tex)) | Graded simultaneous root/range requirements, intermediate reflection principles between I1 and I0, and iterated and sharp-decorated variants. |
| 22. [Coherent Towers of Rank Embeddings](articles/coherent-towers.pdf) ([TeX](articles/coherent-towers.tex)) | Next-face application and coherent rank towers, bounded reflection and a one-supercompact relative upper construction for the stated whole-tower theory. |
| 23. [Graph Algebras and Numerical Separation Beyond I0](articles/higher-graph-algebra.pdf) ([TeX](articles/higher-graph-algebra.tex)) | Recognized graph algebra, genuine-actor numerical classifier, support quotient and canonical next-lift banks. Strict full-axiom reflection at each finite stage and reflection of the recursive finite union in one model at the marked ω stage. With the local Θ-bound and genuine verifier, additionally reflects λ⁺ iterations of the entire intrinsic E operator. Explicit full-receipt and surviving-actor hypotheses; no autonomous finite-table recurrence. |
| 24. [Pointed Matrix Constraints and an Endogenous Type-Omission Hierarchy](articles/pointed.pdf) ([TeX](articles/pointed.tex)) | Exact seed and type-omission characterizations, propagation to higher measure degrees and reflection comparisons under the stated source axioms. |
| **V. Sharps, measures and reflection** | |
| 25. [Tied Sharp Banks and a Relative Reflection Hierarchy Beyond I0](articles/tied-sharp-banks.pdf) ([TeX](articles/tied-sharp-banks.tex)) | Prescribed-length canonical histories and relative reflection by transitive models. |
| 26. [Endogenous Sharp Promotion and Reflection at Rank-into-Rank Heights](articles/endogenous-sharp-promotion.pdf) ([TeX](articles/endogenous-sharp-promotion.tex)) | Intrinsic prewellorder horizons, exact degree and whole-block reflection comparisons. Includes least-measurable length, self-indexed first fixed point, and Veblen diagonal block histories with actual smaller-model comparisons. The common sufficient upper is ultraexactingness below a measurable; the standard E⁰ alignment retains the named-envelope guard. |
| 27. [Constructibility Degrees of Endogenous Sharp Promotion](articles/sharp-degree-algebra.pdf) ([TeX](articles/sharp-degree-algebra.tex)) | Degree and join comparisons, and exact minimum sharp completion by old owner books or simply cofinal old prewellorder lengths. Generic examples are distinguished from surviving elementary actors. |
| 28. [Rank-Stock Algebras and Endogenous Sharp Hierarchies](articles/rank-stock-algebras.pdf) ([TeX](articles/rank-stock-algebras.tex)) | Rankwise limit births spend exactly one more indiscernible slot; cofinal old-rank stocks and one all-old-cut prewellorder characterize the genuine next sharp degree. Complete finite word, hereditary tree and finite-support collapse grammars index strict marked smaller-model reflection hierarchies. |
| 29. [Compatible Measure Promotion and Critical-Point Clocks above I0-Sharp](articles/compatible-measure-promotion.pdf) ([TeX](articles/compatible-measure-promotion.tex)) | Characterization of compatible measure extensions and exact critical-boundary tests for the extension factor. |
| 30. [Fine Measures Beyond a Low-Named Constructible Universe](articles/fine-measure-boundary.pdf) ([TeX](articles/fine-measure-boundary.tex)) | Old-seed forcing obstruction, regular-rank construction from a measurable, linked-cell preservation, and genuine-sharp moving-carrier fine measures on old algebras. No construction of a singular full-carrier measure retaining I0. |
| 31. [The Analytic Boundary of Finite Normal-Measure Towers](articles/descriptive-masks.pdf) ([TeX](articles/descriptive-masks.tex)) | Exact ambient λ-analytic characterization of the finite-coordinate grammar and diagonal; relative representation uses Cramer's partial-domain convention, full low carrier, and the specified normal scales >λ (with empty word allowed). The λ⁺ alphabet is an ambient bound, not a relative attained selector. |
| 32. [Compactness and Invariant Probability at I0](articles/i0-compactness.pdf) ([TeX](articles/i0-compactness.tex)) | Local-to-global coloring obstructions, invariant atomless probability and the prepared regular-model fine-measure comparison. |
| 33. [A Reflection Hierarchy of Laver-Inspired Large Cardinal Axioms](articles/reflection-flagship.pdf) ([TeX](articles/reflection-flagship.tex)) | Canonical sharp histories, transported relative transitive models, four-stage reflection and the I0-sharp to I0-plus comparison; relates the new intrinsic and graph-lift ladders, including the local-bound λ⁺ comparison, without identifying their exact positions. The canonical OD low-bank horizon extends the stated HOD-Berkeley and ω-strong measurability comparisons under fixed-seed ultraexactness; the stronger source gives local sharp closure, not a global actor. No consistency assertion or numerical finite-table realization of the entire hierarchy. |

## Reading and evidence

The linked earlier guides preserve their exact theorem and verification scope.
The collected edition contains the revised manuscripts themselves; the
older artifact is not automatically a formal proof of every revision.
Each paper states its mathematical hypotheses and gives the corresponding arguments.
The public evidence guides distinguish finite computations, conventional proofs and
formalizations.

The articles retain standalone presentation and the author byline. Public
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
