# Arithmetic realization of clock-native collapse terms

This optional package extends [finite-order-collapsing](../finite-order-collapsing/)
with the literal primitive-recursive raw syntax and its PRA proof transport.
The intrinsic term grammar and finite-support operators stay in the core
package; the older arithmetic-model proof helpers are reused here.

- `ClockNativeRawCompare`, `ClockNativeRawLegal`, `ClockNativeBits`:
  all-input PR comparison, legality and strict comparison.
- `ClockNativeParity`, `ClockNativeLegalityParity`, `ClockNativeRawImage`,
  `ClockNativeBijection`, `ClockNativeIsomorphism`:
  exact comparison and legality correspondence, raw image, and
  isomorphism of all accepted raw codes with the legal stage-zero host terms.
- `ClockNativeMarkerEmbedding`: a fixed-width actual physical-history
  embedding into the raw term order.
- `ClockNativeObject.collapseObjectDescent`: literal empty-context PRA
  derivation transporting a supplied original source descent derivation
  to the actual raw legality and strict comparison formula.

The full well-foundedness of the recursively supported term order is a
separate calibration statement; the raw decision and order-isomorphism
theorems do not assume it. Build using Lean 4.36.0 and `lake build`.
