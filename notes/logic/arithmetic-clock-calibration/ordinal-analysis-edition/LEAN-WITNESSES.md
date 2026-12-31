# Direct Lean witness crosswalk

This supplements the [80-statement evidence index](EVIDENCE.md). Each section is keyed by its stable claim ID in [claim-index.json](claim-index.json). The links below are pinned to the source snapshot of 31 December 2026, not supplied as a substitute for the corresponding mathematical proof. This is a selected crosswalk; an unlisted claim is not an assertion of missing formal evidence.

## Article 4, Theorem 13.1 — autonomous operator closure

Claim ID: `4:thm:autonomous-closure`

| Component | Exact Lean declaration | Scope |
|---|---|---|
| Fixed-cut proof in the same finite-order arithmetic | [`NativeLongAsk.OrderSemantic.AggregateCalibration.prefixCutStock`](https://github.com/Mira-Cult/math/blob/8df0a6eccc596a6e6afce546875c2fe310bce5d4/lean/ordinal-analysis-adapters/aggregate-clock-mathlib-436/AggregateCutoffCertificate.lean#L127) | Accepted literal Stock proof for the actual finite prefix. |
| Order presented by the upper proof | [`NativeLongAsk.OrderSemantic.AggregateCalibration.paddedCutType`](https://github.com/Mira-Cult/math/blob/8df0a6eccc596a6e6afce546875c2fe310bce5d4/lean/ordinal-analysis-adapters/aggregate-clock-mathlib-436/AggregatePaddedCutType.lean#L130) | Exact all-natural order type, including the initial ω padding. |
| Exact grade and union ordinals | [`NativeLongAsk.OrderSemantic.AggregateCalibration.fullOrderTypeNorm` and `fullUnionExact`](https://github.com/Mira-Cult/math/blob/8df0a6eccc596a6e6afce546875c2fe310bce5d4/lean/ordinal-analysis-adapters/aggregate-clock-mathlib-436/AggregateFullCalibration.lean#L254-L261) | Equalities for the actual full grade orders and their union, not only stage suprema. |
| Uniform effective embedding | [`NativeLongAsk.OrderSemantic.compileUniformClockDefaultCorrect`](https://github.com/Mira-Cult/math/blob/8df0a6eccc596a6e6afce546875c2fe310bce5d4/lean/ordinal-analysis-adapters/aggregate-realizer-mathlib-436/OrdinalAnalysisAdaptersAggregateRealizerMathlib436/ClockExecutableCompiler.lean#L251-L263) | The total recursive injection and accepted Stock proof share the selected stage's literal comparator. The independent target grammar does not contain a proof predicate. |

The first three modules are roots of [aggregate-clock-mathlib-436](https://github.com/Mira-Cult/math/tree/8df0a6eccc596a6e6afce546875c2fe310bce5d4/lean/ordinal-analysis-adapters/aggregate-clock-mathlib-436). The fourth is in [aggregate-realizer-mathlib-436](https://github.com/Mira-Cult/math/tree/8df0a6eccc596a6e6afce546875c2fe310bce5d4/lean/ordinal-analysis-adapters/aggregate-realizer-mathlib-436). The finite prefix used for the upper proof and the selected single stage used by the compiler are distinct presentations. The latter is proved well-founded by its own literal proof. The proof search used to select an admitted input derivation does not generate or order target terms.

## Article 1, Propositions 9.4–9.5; Article 4, Proposition 5.5 — ordinal-value comparison and majorants

Claim IDs: `1:prop:orbit-comparison`, `1:prop:majorant-obstruction`, `4:prop:orbitobstruction`.

- [`OrbitValues.lean`](https://github.com/Mira-Cult/math/blob/8df0a6eccc596a6e6afce546875c2fe310bce5d4/lean/ordinal-analysis-examples/OrdinalAnalysisExamples/OrbitValues.lean): generic `noOrdinalTieBreak` and bounded-orbit majorant obstruction.
- [`noLiteralOrbitEquality` and `noPureExtensionalMajorantOrbitWitnesses`](https://github.com/Mira-Cult/math/blob/8df0a6eccc596a6e6afce546875c2fe310bce5d4/lean/ordinal-analysis-adapters/aggregate-realizer-mathlib-436/OrdinalAnalysisAdaptersAggregateRealizerMathlib436/LiteralOrbitObstruction.lean#L86-L126): literal pure grade-zero Orbit witnesses with ω and ω² values, total recursive term coding, and the all-grade obstruction using calibrated cofinality for the pure root grammar.

The generic tie-break result and literal equality result have different proof roots; the latter does not by itself provide a comparator or isomorphism for the entire extended decorated syntax. See also the [capability obstructions guide](../../../../lean/ordinal-analysis-adapters/OBSTRUCTIONS.md).

## Article 3, Corollary 7.5 — exact recursive intrinsic-block order

Claim ID: `3:alg:cor:intrinsic-block`.

- [`rootEntryC`, `rootEntrySound`, `rootEntryComplete`](https://github.com/Mira-Cult/math/blob/49f5380539a33d3a060af6ead86679e783acf3bc/lean/ordinal-analysis-adapters/laver-ordinal-436/NativeAnnotatedChartRoster.lean) establish the recursively coded roster for exactly the original independently typed roots, including the actual finite receipt checks.
- [`nameTestsC`, `intrinsicNameOrderExact`, `intrinsicChartBlock`](https://github.com/Mira-Cult/math/blob/49f5380539a33d3a060af6ead86679e783acf3bc/lean/ordinal-analysis-adapters/laver-ordinal-436/NativeAnnotatedChartOrder.lean) give decidable natural-name membership, recursive comparison, exact ordinal and whole-block isomorphism for every chart.
- [`NativeAnnotatedChartCapabilities.lean`](https://github.com/Mira-Cult/math/blob/49f5380539a33d3a060af6ead86679e783acf3bc/lean/ordinal-analysis-adapters/laver-ordinal-436/NativeAnnotatedChartCapabilities.lean) registers the corresponding well-ordered notation, exact cut exhaustion and recursive numerical realization dictionaries. No primitive-recursive claim for the whole roster or claim about the sparse designated-root spectrum is made.

## Article 6, Theorem A.1 — finite-ID history labels

Claim ID: `6:thm:id-label`.

[`historyLabel`, `historyLabelLegal`, and `historyLabelStrict`](https://github.com/Mira-Cult/math/blob/467c92169d809b82ea164941ab0bc250429b03b1/lean/parameter-free-readers/ParameterFreeReaders/BuchholzIDHistoryLabels.lean#L131-L166) use ordinary full-language finite-ID source proofs, legal numerical paths, and the exact finite-bank bound. [`BuchholzIDStandard.lean`](https://github.com/Mira-Cult/math/blob/467c92169d809b82ea164941ab0bc250429b03b1/lean/parameter-free-readers/ParameterFreeReaders/BuchholzIDStandard.lean) is the actual unrestricted leastness calculus. The construction of such a derivation from every accepted **alias-free** positive reader is now also checked (see the next entry); extracting proofs from nonempty named alias banks remains a separate obligation.

## Article 2, Theorem 6.2 — exact physical arrow floor

Claim ID: `2:th:arrow-floor`.

- [`ArrowFloorExact.lean`](https://github.com/Mira-Cult/math/blob/3b34531f9cd08aa124c5bafaef8c2cc40ad91d96/lean/laver-ordinal-mathlib/ArrowFloorExact.lean#L25-L32): `physicalFloorStrict`, `historyFloorStrict`, `arrowFloorExact`, exact ε₀ upper and matching suprema for all legal full/prompt histories and the padded history order.
- [`ArrowFloorProgressive.lean`](https://github.com/Mira-Cult/math/blob/4ad3a1e6f664743b44d5cd15827df10f7f017d17/lean/graded-clock-aca-proof/GradedClockACAProof/ArrowFloorProgressive.lean): literal original `arrowFloorWF` proof for every fixed width, using the exact shared ACA₀ source formula. [`FixedWidthWF.lean`](https://github.com/Mira-Cult/math/blob/796e7cba71af90d199c82ec8892601e2a760a201/lean/ordinal-analysis-adapters/arrow-floor-aca-436/OrdinalAnalysisAdaptersArrowFloorACA436/FixedWidthWF.lean): actual named-base and exact formula-meaning dictionary. The distinct restricted PA(B) proof object is not asserted here; the arbitrary-arithmetic-model result is checked.

## Article 4, Theorem 9.2 — classical initial segments

Claim ID: `4:th:classical-collapse-prefix`.

- [`ClassicalPolynomialUpper.lean`](https://github.com/Mira-Cult/math/blob/54eba0ad161e1f3b18c5a78dd599e257ed5f7a66/lean/ordinal-analysis-adapters/buchholz-mathlib-436/OrdinalAnalysisAdaptersBuchholzMathlib436/ClassicalPolynomialUpper.lean): exact first three ordinary least-collapse values.
- [`GoodsteinOrdinaryLower.lean`](https://github.com/Mira-Cult/math/blob/ba7bdc7881dc8070373c2728064b1984dab64a4f/lean/ordinal-analysis-adapters/buchholz-mathlib-436/OrdinalAnalysisAdaptersBuchholzMathlib436/GoodsteinOrdinaryLower.lean): fourth exact minimum.
- [`ClassicalAnchorGenerated.lean`](https://github.com/Mira-Cult/math/blob/437ca9a95591df3b81cc06823a5f56bdc358f339/lean/ordinal-analysis-adapters/buchholz-mathlib-436/OrdinalAnalysisAdaptersBuchholzMathlib436/ClassicalAnchorGenerated.lean): exact generated first four ordinal intervals in a single least collapse. Literal marker predecessor comparison is verified separately in the same package.

## Article 4, Theorem 4.13 — full ω-index boundary (partial)

Claim ID: `4:th:omega-fixedpoint`.

[`FullImage.lean`](https://github.com/Mira-Cult/math/blob/f6df2e5823b94cecb79bbfb456a6697770ba9310/lean/ordinal-analysis-adapters/buchholz-mathlib-436/OrdinalAnalysisAdaptersBuchholzMathlib436/FullImage.lean), [`FullNumericOrder.lean`](https://github.com/Mira-Cult/math/blob/f6df2e5823b94cecb79bbfb456a6697770ba9310/lean/ordinal-analysis-adapters/buchholz-mathlib-436/OrdinalAnalysisAdaptersBuchholzMathlib436/FullNumericOrder.lean), and [`FullPaddedOrder.lean`](https://github.com/Mira-Cult/math/blob/f6df2e5823b94cecb79bbfb456a6697770ba9310/lean/ordinal-analysis-adapters/buchholz-mathlib-436/OrdinalAnalysisAdaptersBuchholzMathlib436/FullPaddedOrder.lean) verify the actual full-index conventional order and its PR all-natural comparator of exact independent ordinary type. The object-theoretical Z₂ well-ordering proof is a separate unfinished formalization.

## Article 6, Theorem 1.1 — positive alias-free source extraction (partial)

Claim ID: `6:thm:main`.

- [`aliasFreeSource`](https://github.com/Mira-Cult/math/blob/c873e80b0ff962a343a3ff233fee1321dbad5963/lean/parameter-free-readers/coding-adapter/ParameterFreeReadersCoding/WitnessedPositive.lean#L27) constructs a finite proof schema by induction on the original positive acceptance derivation: all local primitive and recursive rules, nonlocal application and lambda, generalization and local specialization.
- [`aliasFreeConfig`, `aliasFreeHistory`, `aliasFreeLabelStrict`, `aliasFreeLabelLegal`](https://github.com/Mira-Cult/math/blob/c873e80b0ff962a343a3ff233fee1321dbad5963/lean/parameter-free-readers/coding-adapter/ParameterFreeReadersCoding/PositiveReaderConfig.lean#L51-L85) give an actual ordinary finite ID source proof of the original runtime configuration and augmented history top, then strict legal conventional labels along every legal history. The bank has three rows. The original typing judgment is Prop-valued, so the chosen source-proof witness is noncomputable despite the explicit rule constructors; no uniform executable selector or unconditional sharp one-row/no-alias proof is asserted. Nonempty named alias banks remain outside this checked result.

## Article 4, Theorems 4.5 and 5.1 — iterative collapse and local position syntax (partial)

Claim IDs: `4:th:iterative`, `4:th:orbitsyntax`.

- [`highIterative`](https://github.com/Mira-Cult/math/blob/a4c2cddd6671070ca550c912d2a10c1a58b3a92f/lean/ordinal-analysis-adapters/orbit-positions-436/OrdinalAnalysisAdaptersOrbitPositions436/IterativeRules.lean#L86), [`highMonotone`, `highSequenceStrict`](https://github.com/Mira-Cult/math/blob/a4c2cddd6671070ca550c912d2a10c1a58b3a92f/lean/ordinal-analysis-adapters/orbit-positions-436/OrdinalAnalysisAdaptersOrbitPositions436/IterativeMonotone.lean#L15-L110), [`branchLabels`, `branchStrict`](https://github.com/Mira-Cult/math/blob/a4c2cddd6671070ca550c912d2a10c1a58b3a92f/lean/ordinal-analysis-adapters/orbit-positions-436/OrdinalAnalysisAdaptersOrbitPositions436/IterativeStrict.lean#L42-L117) check the generalized high-argument iteration and local descent. [`towerLegal`, `topChildCofinal`, `topSequenceBefore`, `topSequenceCover`](https://github.com/Mira-Cult/math/blob/a4c2cddd6671070ca550c912d2a10c1a58b3a92f/lean/ordinal-analysis-adapters/orbit-positions-436/OrdinalAnalysisAdaptersOrbitPositions436/IterativeTop.lean#L62-L133) give a legal cofinal top tower and a strict cofinal bottom sequence. This is not full legality/cofinality at every node nor the exact ordinary ordinal-value theorem.
- [`positionComparePR`, `positionCompareExact`](https://github.com/Mira-Cult/math/blob/a4c2cddd6671070ca550c912d2a10c1a58b3a92f/lean/ordinal-analysis-adapters/orbit-positions-436/OrdinalAnalysisAdaptersOrbitPositions436/PositionSyntax.lean#L161-L166), [`PositionConstructors.lean`](https://github.com/Mira-Cult/math/blob/a4c2cddd6671070ca550c912d2a10c1a58b3a92f/lean/ordinal-analysis-adapters/orbit-positions-436/OrdinalAnalysisAdaptersOrbitPositions436/PositionConstructors.lean) and [`collapseEncoding`](https://github.com/Mira-Cult/math/blob/a4c2cddd6671070ca550c912d2a10c1a58b3a92f/lean/ordinal-analysis-adapters/orbit-positions-436/OrdinalAnalysisAdaptersOrbitPositions436/PositionCollapse.lean#L105-L145) establish the actual local structural constructor encodings and literal primitive-recursive comparator. [`NumericConversion.lean`](https://github.com/Mira-Cult/math/blob/a4c2cddd6671070ca550c912d2a10c1a58b3a92f/lean/ordinal-analysis-adapters/orbit-positions-436/OrdinalAnalysisAdaptersOrbitPositions436/NumericConversion.lean) and [`NumericOperators.lean`](https://github.com/Mira-Cult/math/blob/a4c2cddd6671070ca550c912d2a10c1a58b3a92f/lean/ordinal-analysis-adapters/orbit-positions-436/OrdinalAnalysisAdaptersOrbitPositions436/NumericOperators.lean) prove the elementary numerical operator conversions. The comparison is on positions in a common generated operand, not extensional comparison of arbitrary pure programs. The later [`collapseEffective`](https://github.com/Mira-Cult/math/blob/5ad59cae9db01b4062b7d4ecfb61cb9b5e0e79fc/lean/ordinal-analysis-adapters/orbit-positions-436/OrdinalAnalysisAdaptersOrbitPositions436/CollapseEffective.lean#L64) and [`Effective.positionMap`, `RecursivePositionMap.fundamental`, `EffectiveIndex.positions`](https://github.com/Mira-Cult/math/blob/5ad59cae9db01b4062b7d4ecfb61cb9b5e0e79fc/lean/ordinal-analysis-adapters/orbit-positions-436/OrdinalAnalysisAdaptersOrbitPositions436/EffectiveIndex.lean#L29-L89) establish complete operator-level recursive conversions, decidable image, exact common comparator and recursive fundamental-sequence transport for all the constructors on jointly recursive operand inputs. The arbitrary higher-type pure-expression evaluation and full normalized fundamental-sequence theorem remain separate. [`IterativeTypes.lean`](https://github.com/Mira-Cult/math/blob/5ad59cae9db01b4062b7d4ecfb61cb9b5e0e79fc/lean/ordinal-analysis-adapters/orbit-positions-436/OrdinalAnalysisAdaptersOrbitPositions436/IterativeTypes.lean) also checks the literal auxiliary type formation of the iterative transformer, not its actual polymorphic term implementation.

## Article 4, Corollary 10.4 — actual U with a clock tail (partial)

Claim ID: `4:cor:buchholz-prefix`.

- [`ambientCollapse`, `combinedExactMarker`, `combinedGeneratedU`](https://github.com/Mira-Cult/math/blob/801866f1eb6e8c6e70045657bcf7213be704b35b/lean/ordinal-analysis-adapters/buchholz-mathlib-436/OrdinalAnalysisAdaptersBuchholzMathlib436/UAmbientCollapse.lean#L23-L40), [`combinedDilatorCollapse`, `combinedDilatorMarker`](https://github.com/Mira-Cult/math/blob/801866f1eb6e8c6e70045657bcf7213be704b35b/lean/ordinal-analysis-adapters/buchholz-mathlib-436/OrdinalAnalysisAdaptersBuchholzMathlib436/UDilatorTail.lean#L68-L79) give the actual least combined collapse and exact U prefix under verified host tail-order and countability hypotheses; the latter handles well-order-preserving finite-support functors that preserve countability.
- [`clockPrefixedMarker`, `clockCutoffPrefixedMarker`, `masterPrefixedMarker`](https://github.com/Mira-Cult/math/blob/2e74f28a82501e1faaec14b47107fab668c3fa14/lean/ordinal-analysis-adapters/buchholz-clock-436/OrdinalBuchholzClock.lean#L80-L104) instantiate the actual grade, fixed width-cutoff and master clock tails. These are ambient host theorems, not literal same-sort arithmetic proofs for the combined named cuts.

## Article 1, Proposition 7.5 — literal certificate soundness (partial)

Claim ID: `1:prop:goodstein-separator`.

- [`LiteralCompleteSoundness.lean`](https://github.com/Mira-Cult/math/blob/0c09b9733fdf86f0de6e6e21426f2d75405e275b/lean/pra-l2-bridge-mathlib-436/PRAL2BridgeMathlib436/LiteralCompleteSoundness.lean) proves `axiomTruthAll` for all 21 actual rows from the seven coded-model clauses, `proofSound` for the represented proof body, and `certificateSound` for arbitrary accepted raw certificate codes in the literal object calculus. The last theorem assumes `ModelClauses` and the actual designated additional premise `ExtraTruth`, asserting its satisfaction at every assignment. There is no remaining arbitrary axiom-truth premise. The actual primitive-recursive recurrence and source graph arithmetic were independently checked. This does not prove literal diagonal totality, the dynamic totality-formula readback, the implication from the coded model existence principle to the designated totality sentence, or the full separation/equality theorem.

## Replay scope

The linked modules were checked with Lean 4.36.0. The original named 14-root Nanoda check reported in Article 7 applies to that historical closure; it is not a receipt for every later declaration linked here. For reproducibility, use the package lock at the pinned source revision and check the imports, declarations and axiom reports for the selected component; a successful source build or `#check` alone is not an independent-kernel replay.
