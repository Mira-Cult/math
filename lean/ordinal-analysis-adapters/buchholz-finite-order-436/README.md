# Ordinary full-index Buchholz: literal finite-order proof

This optional adapter binds the literal all-natural-number PR presentation of the generalized ordinary Buchholz terms (indices 0,1,…,ω) to the original Stock Z₂ proof checker. The underlying interpretation and order are in `buchholz-mathlib-436`; generic visible ν-fixedpoint preservation is in `finite-order-analysis`. The strict ordinal bound uses the independently verified native reader theorem in `laver-ordinal-mathlib`.

- `FullObjectWO.omegaIndexStock` constructs proof existence for the actual represented well-order formula, using completeness in arbitrary original Henkin models, with all nonstandard-code laws checked.
- `FullCalibration.exactPresentType` and `fullBenchmark_lt_Z2` identify the actual PR presentation with the ordinary full-index ordinal and bound it strictly below the Z₂ norm.
- `FullCapability.fullObjectWF` supplies the theory-neutral actual-base/actual-formula/actual-order proof contract; `fullMeaning` directly proves equivalence using standard formula semantics. This is proof existence, not a primitive-recursive proof printer.

The exported declarations are in namespace `ClassicalBuchholz.FullObject`. All statements refer to the same literal padded comparison. No second proof calculus is introduced.
