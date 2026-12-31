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

[`historyLabel`, `historyLabelLegal`, and `historyLabelStrict`](https://github.com/Mira-Cult/math/blob/467c92169d809b82ea164941ab0bc250429b03b1/lean/parameter-free-readers/ParameterFreeReaders/BuchholzIDHistoryLabels.lean#L131-L166) use ordinary full-language finite-ID source proofs, legal numerical paths, and the exact finite-bank bound. [`BuchholzIDStandard.lean`](https://github.com/Mira-Cult/math/blob/467c92169d809b82ea164941ab0bc250429b03b1/lean/parameter-free-readers/ParameterFreeReaders/BuchholzIDStandard.lean) is the actual unrestricted leastness calculus. The independent construction of such a derivation from every accepted parameter-free reader is a different theorem.

## Replay scope

The linked modules were checked with Lean 4.36.0. The original named 14-root Nanoda check reported in Article 7 applies to that historical closure; it is not a receipt for every later declaration linked here. For reproducibility, use the package lock at the pinned source revision and check the imports, declarations and axiom reports for the selected component; a successful source build or `#check` alone is not an independent-kernel replay.
