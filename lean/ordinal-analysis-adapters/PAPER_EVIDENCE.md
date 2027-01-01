# Paper-level evidence for the matrix

● links to a mathematical proof or matching source-level evidence; ✓ denotes an exact installed Lean witness. A paper mark does not imply kernel verification of the whole theorem. For the full edition, its proof status, and individual PDFs, see the [research edition](../../notes/logic/arithmetic-clock-calibration/ordinal-analysis-edition/).

## Finite-order calibration

- [Article 2](../../notes/logic/arithmetic-clock-calibration/ordinal-analysis-edition/02-graded-clock/manuscript.tex): Theorem 1.1 (th:scale), the compiler width argument and fixed-width history-order proof.
- [Article 3](../../notes/logic/arithmetic-clock-calibration/ordinal-analysis-edition/03-left-distributive-charts/manuscript.tex): Arithmetic calibration (th:calintro), Theorem 7.4 (alg:thm:cal). Native charts, not a blanket physical equivalence.
- [Article 4](../../notes/logic/arithmetic-clock-calibration/ordinal-analysis-edition/04-collapsing-functions/manuscript.tex): exact ordinal-operator calibration (th:orbitcal), terminal collapse (th:collapsebound), clock-native collapse (th:clockcollapse); distinguish typed-cost and clock-native presentations.

## Reading strategies

[Article 5](../../notes/logic/arithmetic-clock-calibration/ordinal-analysis-edition/05-reading-strategies/manuscript.tex): chronological rank (lem:chron), Batches (th:batch), Single questions (th:single), Optimal reading in order (th:recurrent), Optimal costs are cofinal (th:cofinal). The unrestricted problem permits noncomputable strategies.

## Reader selector

[Article 2](../../notes/logic/arithmetic-clock-calibration/ordinal-analysis-edition/02-graded-clock/manuscript.tex): Effective exact realization (cor:rank-selector), Effective union selector (cor:master-rank-selector). Exact visible reader rank, not physical rank or primitive-recursive production. The [fixed and union rank selector dictionaries](laver-ordinal-436/NativeRankSelectorCapabilities.lean) now check exact rank equality and spectrum for actual executable Lean term producers; [numerical name orders](laver-charts-436/NativeRankNameNotation.lean) have literal PR comparisons. The [recursive selector dictionaries](laver-ordinal-436/NativeReaderRecursiveCapabilities.lean) additionally realize the exact same selection in the actual deterministic recursive-machine backend.

## Orbit selector

[Article 4](../../notes/logic/arithmetic-clock-calibration/ordinal-analysis-edition/04-collapsing-functions/manuscript.tex): Exact spectra and selection (cor:orbit-spectrum). Total recursive selection from primitive-recursively legal finite Cantor lists for pure Orbit expressions without G; no extensional root comparison.

## Effective batching

[Article 5](../../notes/logic/arithmetic-clock-calibration/ordinal-analysis-edition/05-reading-strategies/manuscript.tex): Effective finite-position bounds (th:effective-position) and Computable batch dichotomy (th:effective-batch). Applies to computable copies of ω+1 relative to X, not every theory.

## Raw clock-native PRA

[Article 4](../../notes/logic/arithmetic-clock-calibration/ordinal-analysis-edition/04-collapsing-functions/manuscript.tex): Contradiction reduction to clock-native collapse (cor:clock-collapse-pra), based on [Article 2](../../notes/logic/arithmetic-clock-calibration/ordinal-analysis-edition/02-graded-clock/manuscript.tex) Literal contradiction descent (th:pra-contradiction). The [canonical current numerical proof checker](../finite-order-collapsing-arithmetic/FiniteOrderCollapsingArithmetic/ClockNativeChecker.lean) now supplies literal fixed-grade and union collapse derivations, and the [exact neutral weak-base descent dictionary](collapse-arithmetic-436/OrdinalAnalysisAdaptersCollapseArithmetic436/CanonicalPRA.lean) binds the standard-model formula interpretation; the historical bare original checker specialization in the article remains a distinct proof obligation. Not typed-cost or padded syntax.

## Aggregate-operator closure

[Article 4, Theorem 13.1](../../notes/logic/arithmetic-clock-calibration/ordinal-analysis-edition/04-collapsing-functions/manuscript.tex): one aggregate operator per finite type-and-formation budget, joins before application, effective substitution closure, literal increasing initial cuts at each grade, provable cut well-foundedness and recursive embeddings from every fixed physical history order. The union reaches the exact norm at every finite order and Zω. The [concrete syntax adapter](aggregate-436/README.md) checks actual stage synthesis and bounded formation exhaustion, and the neutral core now defines the independent AggregateOperatorGeneration contract. The [full finite-kind semantic profile](aggregate-436/README.md) now proves actual source/potential order embeddings into synthesized stages, host well-foundedness and grade-local initial exhaustion, using genuine pure evaluator meanings. The [fixed-stage traversal adapter](aggregate-traversal-436/README.md) now gives the actual accepted same-sort Stock WO formula for the padded PR comparison and exact isomorphism to the structural stage's valid numerical subtype. The [exact calibration adapter](aggregate-clock-mathlib-436/README.md) verifies the independently generated stage supremum and literal full grade ordered sum against the same established clock norm, and their union supremum. It also verifies each literal finite initial prefix with separators, its exact numerical valid subtype, the all-N padding type ω plus that prefix, and the literal same-grade Stock WO proof. In [AggregateCapabilities.lean](aggregate-clock-mathlib-436/AggregateCapabilities.lean), the linked SupremumCalibration, FormulaMeaning, ObjectWF, PerGradeCuts and EffectiveWellOrderedNotation dictionaries bind these real orders and source formulas. PerGradeCuts concerns each separate grade; the stronger UniformTheoryHierarchy requires new single-master initial-grade data. Neither canonical bare-expression equality nor that initial-grade master contract is asserted. Effective history embeddings are separately scoped and are not inferred from ordinal equality.

## Trace-indexed ordinary collapse

[Article 4, Theorem 15.1](../../notes/logic/arithmetic-clock-calibration/ordinal-analysis-edition/04-collapsing-functions/manuscript.tex#L6344)
constructs a single ordinary collapse for each finite grade and the finite-order union from the independently generated aggregate trace basis. Its countable numerical label alphabet has individually finite arities. Each primitive takes the actual tuple of ordinal arguments, the least ambient collapse gives the structural interpretation, and the finite-term legality and comparison are exact. The ordinary values are the full initial interval below the calibrated ordinal. The actual width maps are effective embeddings; no uniform rank-exact source selector or additional weak-base proof is implied. This is a paper-level instance of Notation.IndexedOrdinalGeneration.
