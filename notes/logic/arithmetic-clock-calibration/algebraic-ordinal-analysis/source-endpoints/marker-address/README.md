# Primitive-recursive marker addresses: selected checked sources

**Current source:** the checked present-day modules referenced below have moved to the [shared algebraic ordinal-analysis library](../../../../../../lean/algebraic-ordinal-analysis/README.md). Historical replay receipts and older source excerpts retain their original scope.

These sources accompany [An Algebraic Ordinal Analysis of Finite-Order Arithmetic](../../README.md). The generic comparator is available as the optional public module [GradedClocks.MarkerAddress](../../../../../../lean/graded-clocks/GradedClocks/MarkerAddress.lean). The other seven files are the **exact checked source bodies**, not a configured standalone package. This release does not include the full historical native-algebra or original-seed-recoder dependency cones.

## Results and coverage

| Source | Principal declaration or purpose |
|---|---|
| [MarkerAddressModel.lean](../../../../../../lean/algebraic-ordinal-analysis/MarkerAddressModel.lean) | Arbitrary PRA model packed-word append and bounded-scan invariants. |
| [MarkerAddressPRA.lean](../../../../../../lean/algebraic-ordinal-analysis/MarkerAddressPRA.lean) | `ObjectProof.localDescentProof`: literal empty-context object-PRA proof of the guarded append implication. |
| [MarkerNativeCodec.lean](MarkerNativeCodec.lean) | Concrete native term, type, source-receipt and macro codecs. |
| [MarkerNativeMacro.lean](MarkerNativeMacro.lean) | Numerical quiet and macro checkers and their exactness interface. |
| [MarkerNativeRelational.lean](MarkerNativeRelational.lean) | `actualSourceExact`, `actualMacroExact`, `quietPR_exact`; exact literal Selected-step and macro checkers. |
| [MarkerNativeSyntax.lean](MarkerNativeSyntax.lean) | `actualSyntaxFlagExact`: literal eight-sort PR recognizer of canonical numerical syntax on all natural inputs. |
| [MarkerNativeInstance.lean](MarkerNativeInstance.lean) | `markerNativeExact`, `nativeQueryMacro`, `nativeQueryReceipt`, `nativeQueryLeaf`, `rootLocalPRA`: exact actual native macro acceptance, receipt existence at an active query, and local object-PRA descent. |

The generic comparison is strict and linear on all natural numbers; the valid coded block represents the actual chart classes. The guard checks an existing canonical path and one new least accepted receipt; the comparator strictly decreases at the append. The checked root instance specializes this local theorem to the actual native macro checker and the fair diagonal schedule. It does not prove that any supplied contradiction seed produces a primitive-recursive infinite sequence of admitted receipts, nor that reporting every private machine instruction is equivalent to a visible macro extension. The new shorter fixed-root arithmetic upper is a mathematical proof in the manuscript, not a new checked source-theory derivation.

## Verification receipt

A fresh strict Lean 4.36.0 combined-source replay ran all **eight** source bodies (4,843 lines) against previously checked direct external import objects: exit 0, no errors or warnings, no `sorry` commands, and 95 `#print axioms` reports (including repeated reports), each containing only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`, or fewer). This was an exact combined-source stdin check, not a cold Lake build of all dependencies or a claim that the excerpts alone form a public import closure.

The checked body order was: MarkerNativeCodec, MarkerNativeMacro, MarkerNativeRelational, MarkerNativeSyntax, MarkerAddress, MarkerAddressModel, MarkerAddressPRA, MarkerNativeInstance. External imports were collected at the beginning and local file imports omitted in that combined replay.

The direct external imports are:

- `NativeAlgebra.Internal.TypedAskVisibleCompile`
- `ArithmeticCoding.Word`
- `GradedClocks.Internal.ApertureKB`
- `OriginalSeedRecoder.Arithmetic.PRAMap`
- `OriginalSeedRecoder.Arithmetic.PRASkip`
- `PRALogic.Completeness`
- `PRALogic.ModelArithmetic`

The typed-ask and original-seed-recoder relocated packages are not claimed to be available as configured public imports in this release. They are historical verified dependencies. The local numerical checker does not import the old paid-history calibration, model-stage proof geometry, or rank-cut comparison. The generic MarkerAddress dependency is the matching public graded-clocks library.

## Exact source identities (Git blob SHA-1)

- `MarkerAddress.lean`: `a148347e7b78b7179fcd5be3be4de539e8ffa062`
- `MarkerAddressModel.lean`: `3f8e03f94f86358996e6f73714a08f17b8771b61`
- `MarkerAddressPRA.lean`: `d11f25e8caf971377d7c83aac335c2bf2d88c0a2`
- `MarkerNativeCodec.lean`: `8d04c231e5dcd6052df611394763460e53183799`
- `MarkerNativeMacro.lean`: `46b1d624c9425d195fa43761419e2de3f23a78c3`
- `MarkerNativeRelational.lean`: `2ef3cb0d11164ab3d7df39ff31fe62835c614c79`
- `MarkerNativeSyntax.lean`: `b9bbe2a573fe5acdc1a8e74fa862fd89cb874747`
- `MarkerNativeInstance.lean`: `763676c717899b828caa0d8e6fccbd80d8ced365`

Original Lean source is MIT licensed; see the repository license.
