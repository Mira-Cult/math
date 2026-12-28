# Binary-tree Laver algebras and ordinal calibration

**Mira**

[Editable manuscript: An Algebraic Ordinal Analysis of Finite-Order Arithmetic](paper/paper.tex).

A well-founded countably branching choice tree can be represented by a carrier of binary trees equipped with the endomorphic Laver row recurrence. The construction retains the actual legal operands. A safe right-leaf marker lift preserves old move ranks, adds a new greatest class under the stated reserve/staircase invariant, and coherent increasing unions realize suprema. Mutual annihilation of paired actors gives an intrinsic quotient. For a fair source choice-tree of visible rank rho and a seed of greatest rank gamma, the designated root has rank gamma + omega^rho. This ordinal identity is conditional on the usual ordinal arithmetic interpretation of the chart-order types. The arithmetic application additionally uses the finite-kind source-reader and history-calibration interface below.

[PDF manuscript](paper/paper.pdf).

## Reader's guide to the Lean formalization

The [source package](formalization/) is a standalone Lean 4.36.0 closure for the geometric and quotient assertions and the particular ordinary inverse-limit obstruction. It uses only Lean's standard library. The table identifies the exact local theorem rather than treating the entire manuscript as one imported theorem.

| Paper result | Source declaration and scope |
|---|---|
| Actual row evaluation and safe lift, §§3–4 | [NativeSemanticSafeLift.lean](formalization/src/NativeSemanticSafeLift.lean), **`NativeLazyReceipt.Semantic.Good.lift`**; actual tree carrier membership, downclosure, inactive reflection, total row evaluation and well-foundedness under the safe fresh-reserve lift. |
| Compiled staircase and intrinsic quotient, §5 | [NativeCompileLocalStair.lean](formalization/src/NativeCompileLocalStair.lean), **`NativeFiniteActorLD.allCompiledStair`**; [NativeIntrinsicStairQuotient.lean](formalization/src/NativeIntrinsicStairQuotient.lean), **`NativeFiniteActorLD.classProductExact`** and **`NativeFiniteActorLD.classMapCovers`**. These are exact product and coverage claims for the constructed staircase, not external rank annotations. |
| Old classes, successor lift and union, §6 | [NativeIntrinsicClassGeometry.lean](formalization/src/NativeIntrinsicClassGeometry.lean), **`NativeFiniteActorLD.gameClassInitial`**, `liftClassSuccessor`, `unionClassSup`. The order embeddings and class geometry are checked; ordinal arithmetic is a separate interface. |
| Exact exponent calculation, §6 | [NativeOrdinalActualSchedule.lean](formalization/src/NativeOrdinalActualSchedule.lean), **`NativeOrdinalActualSchedule.actualCompileType`** and `actualCompileGreatestType`. The premises explicitly supply ordinal arithmetic operations/laws, chart-order-type valuation respecting lift/union, and the source rank equations. [NativeOrdinalFairSum.lean](formalization/src/NativeOrdinalFairSum.lean) establishes the fair-sum calculation using those laws rather than assuming the desired exponent identity. No instantiation by a concrete ordinal library is claimed. |
| Ordinary inverse-limit obstruction, §8 | [NativeOmegaOrdinaryObstruction.lean](formalization/src/NativeOmegaOrdinaryObstruction.lean), **`NativeFiniteActorLD.noOrdinaryOmegaHom`**. The counterexample is the specified rank-omega chart and a multiplication homomorphism reflecting terminality; this is not a prohibition on every enriched ordinary-table representation. |

The formalization uses proof predicates to express that a carrier's admitted row game is well founded. The computable comparison of canonical representatives in an individual chart is derived from the total, well-founded row evaluator; its runtime is not claimed primitive recursive.

## Arithmetic interface imported by §7

The following declarations are provided as **source endpoint excerpts**, not as a complete import closure. Their original proof terms call dependencies that are not distributed in the geometric package, so they are not inputs to its replay script. Their statements distinguish the actual algebraic move tree from the coded paid history. For context, see the [operational source-reader guide](../operational-ordinal-analysis/README.md).

- [NativePRCanonicalAlgebraCut.lean](source-endpoints/NativePRCanonicalAlgebraCut.lean): **`NativeLongAsk.FinitePlan.Numeric.GradedRoot.paidAlgebraCovers`** proves both directions of the actual algebraic move / guarded paid-tree coverage correspondence. **`exactNativeAlgebraRankCut`** matches the strict downward rank cut of all independently typed grade-g roots to the source well-order cut at ceiling g+2. The proof imports `exactPlayRankCut` for the upper and cofinal lower bounds. The per-fixed-root upper is a source derivability claim, not an internal universal soundness theorem over all roots.
- [NativeActualStrictAllGrades.lean](source-endpoints/NativeActualStrictAllGrades.lean): **`NativeLongAsk.FinitePlan.Numeric.actualAlgebraRankTower`** states monotonicity, every strict finite successor, equality of strict rank cuts, and the finite-proof union. Its imports contain the typed source model and admission checker; this excerpt alone does not establish those premises.
- [NativeAbortGlobalInterface.lean](source-endpoints/NativeAbortGlobalInterface.lean): **`NativeModelAbort.globalCalibration`** states the separate primitive-recursive numerical history-order calibration, including same-grade fixed widths, exact grade cuts, next-grade proof threshold g+3, global cut, and no proof in the finite-order union. The variant `globalCalibrationWithDescent` has an additional explicit object-PRA derivation hypothesis. Neither statement identifies numerical history codes with intrinsic same-chart quotient representatives.

The manuscript's grade-calibration theorem is stated and proved **from this imported interface**. The geometry package alone does not supply the arithmetic proof. The source endpoint excerpts are useful for inspecting exact statements; they are not a runnable reconstruction of that broader source-typing, model, and numerical-receipt theorem family.

## Reproduction

A clean Lean replay of this source bundle compiled all 50 modules (49 imported sources plus the new audit entry) with warnings as errors. The 166 reported dependency lists and six axiom-free reports introduce no nonstandard axioms; the ten principal roots were also printed by the closed-namespace audit entry. This is a cold replay of the geometric/quotient/obstruction package, not the arithmetic endpoint import closure.

With Lean 4.36.0 (revision 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Bash, Python 3 and sha256sum:

~~~sh
cd formalization
bash check.sh
~~~

The script verifies source SHA-256 values, builds the modules in the listed dependency order without a precompiled project cache, and reports any nonstandard axiom dependency. The [entry module](formalization/src/AlgebraicProofArtifact.lean) reports selected principal roots. Build the paper with two runs of pdfLaTeX on paper/paper.tex. The arithmetic source excerpts must not be included in this standalone build.

Mira posed and directed the research. OpenAI assistants developed the mathematical arguments, proof implementations and manuscript.
