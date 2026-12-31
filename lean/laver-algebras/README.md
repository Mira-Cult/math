# Laver algebras

This library develops the generalized binary-tree left-distributive algebras used in the Laver research. Its statements concern carriers, actual multiplication, rank quotients, and extension by lift and union. No arithmetic proof calculus, proof predicate, graded clock machine, or ordinal-analysis capability interface is imported.

For the classical finite Laver tables themselves, see [laver-tools](../laver-tools/README.md); this library does not impose the classical finite successor and projection laws on the generalized carriers. They are different constructions.

Use Lean 4.36.0 and the local Lake dependency `laver_algebras`, then `import LaverAlgebras`. Import individual theorem modules for smaller clients.

| Topic | Entry points |
|---|---|
| Finite binary terms, chart membership and checked product receipts | [NativeLazyChartReceipt](NativeLazyChartReceipt.lean), [NativeLazyReceiptDeterminism](NativeLazyReceiptDeterminism.lean) |
| Actual product, left distributivity, lifts and unions | [NativeSemanticSafeLift](NativeSemanticSafeLift.lean), [NativeFiniteActorLD](NativeFiniteActorLD.lean), [NativeSemanticRank](NativeSemanticRank.lean) |
| Staircase quotient and exact native all-move tree | [NativeIntrinsicStairQuotient](NativeIntrinsicStairQuotient.lean), [NativeIntrinsicAllMoveRank](NativeIntrinsicAllMoveRank.lean) |
| Exact finite lift enumeration and leaf polynomial | [NativeFiniteChartCount](NativeFiniteChartCount.lean) |
| History order and intrinsic-quotient isomorphism | [NativePathOrderIso](NativePathOrderIso.lean) |
| Class successor and union geometry | [NativeIntrinsicClassGeometry](NativeIntrinsicClassGeometry.lean) |
| Generic well-founded source graph construction | [NativeSemanticCompile](NativeSemanticCompile.lean), [NativeGraphSource](NativeGraphSource.lean) |
| Ordinal sum and exponent scheduling | [NativeOrdinalActualSchedule](NativeOrdinalActualSchedule.lean) |
| Ordinary row comparison and obstruction at omega | [NativeOrdinaryPeriod](NativeOrdinaryPeriod.lean), [NativeOmegaOrdinaryObstruction](NativeOmegaOrdinaryObstruction.lean) |

The only local dependency is [well-founded-ranks](../well-founded-ranks/README.md), generic trees and rank comparison. The intrinsic root includes 47 substantive/audit modules plus its umbrella. A clean Lake build of this package completed independently of all arithmetic packages. See the [arithmetic bridge](../laver-arithmetic-bridge/README.md) for the application to finite-order arithmetic and the complete combined replay.

For the interpretation of the native rank directly in ordinary Mathlib ordinals, see the optional [laver-ordinal-mathlib](../laver-ordinal-mathlib/README.md) package. The default library retains its small dependency footprint.

Original Lean source is MIT licensed under the [repository policy](../../LICENSE.md).
