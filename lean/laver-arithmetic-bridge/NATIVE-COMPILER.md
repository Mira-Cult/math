# Native finite-order and Laver-chart proof compiler

The executable source compiler accepts an ordinary certified finite-order arithmetic well-ordering proof and produces a raw typed query term. On any stream of replies it reaches the first failed adjacent comparison, preserving chronological order and using only private selected reductions between queries. The exact native calibration imports `NativeReaderNormalization`, not the optional `ReaderRankUpper` operational comparison. It obtains its same-grade upper certificate from the actual raw source and exact numerical receipt order. It neither enumerates candidate proofs during execution nor uses the physical graded-clock ordinal as a lower bound.

The mathematical endpoint lies in `laver-ordinal-mathlib/NativeExactGradeCalibration.lean`. At each finite arithmetic sort and on their union, the supremum of actual selected-reader ranks and that of the corresponding native algebraic chart actor ranks equal the supremum of certified primitive-recursive well-orders. These are equalities of concrete Mathlib ordinals; the underlying intrinsic chart and source code require no Mathlib.

## Module boundaries

- `typed-query-calculus`: syntax, finite selected step certificates, substitution/renaming, selected mode, annotation shape, chronological traces and terminal determinacy. No arithmetic theory or ordinal rank.
- `laver-arithmetic-bridge`: actual source receipt proof, exact codec alignment, same-sort arithmetic order certificate, typed proof-to-reader compiler, Church/PR and continuation execution, and exact source-to-chart receipt bridge. The receipt verifier proof is one authoritative source family, not a second executable compiler; literal code equalities bind it to the deployed numerical interface.
- `laver-ordinal-mathlib`: intrinsic mathematical rank interpretation, direct upper and lower calibration, and exact source/chart supremum theorems.
- `ordinal-analysis-adapters/laver-charts-436`: fixed-chart notation and guarded PR comparison implementations of the neutral capabilities interface. No Mathlib dependency.

The common substitution and selected-mode proofs previously inside the receipt verifier proof are now intrinsic typed-query-calculus modules. Existing numerical code and receipt syntax remain unchanged. Source proof verification and actual query execution are distinct operations.

## Reproduce

Use the package-pinned Lean 4.36.0 toolchain. From the named packages run:

```sh
cd lean/typed-query-calculus && lake build
cd ../laver-arithmetic-bridge && lake build +NativeReaderBridge
cd ../laver-ordinal-mathlib && lake build +NativeExactGradeCalibration
cd ../ordinal-analysis-adapters/laver-charts-436 && lake build
```

For each certified numerical well-order on all of Nat, `NativeLongAsk.HistoricalQuietGraph.exactProofReaderSourceRank` additionally identifies the rank of the actual compiled reader with the order type, and `exactProofReaderChartRank` gives the corresponding algebraic rank. The final theorem names are `NativeQuery.NativeProofReaderRuntime.proofReaderFailure`, `NativeQuery.NativeProofReaderRuntime.proofReaderTerminal`, and the four `NativeLongAsk.HistoricalQuietGraph.native{Source,Chart}{Grade,Union}Norm` theorems. They report only the standard Lean axioms. No selector for arbitrary ordinals, literal object-PRA proof printer, or physical clock accounting claim is introduced by this package.
