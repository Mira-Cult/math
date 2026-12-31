# Native collapse operator capabilities

The [actual clock-native decorated-history operators](../../finite-order-collapsing/FiniteOrderCollapsing/ClockNativeOperators.lean) have finite supports, exact support naturality/range, and well-order preservation. Their concrete second-type orbit likewise preserves dilators and has finite trace support on predilator inputs.

[OperatorCapabilities.lean](OperatorCapabilities.lean) packages these proofs in the theory-neutral interface. The higher support contract is parameterized by the admission family of input functors; the predilator case uses an actual finite-support dictionary and the canonical finite probes. This is not a stronger claim on arbitrary unsupported order functors. It is also not a proof of the corresponding well-ordering principle in a named object theory or of the full ordinal calibration.

Run `lake build` and `lake env lean --trust=0 -DwarningAsError=true OperatorCapabilities.lean` with Lean 4.36.0.

The separate [canonical marker profile](CollapseMarkerCapabilities.lean)
instantiates exact well-founded order and history-image isomorphism
for a specified finite grade and width.
