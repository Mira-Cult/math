# Conventional finite-index Buchholz cuts

This adapter depends on the intrinsic parameter-free reader/conventional
notation library and the shared arithmetic-coding ABI. It does not
depend on graded clocks.

For every positive finite row index `m` and natural `k`,
`cutWellOrdered m k` verifies the legal strict cut below D₀(Dₘᵏ0).
`cutEffective m k` instantiates the effective ordinal-notation
interface with canonical natural codes, exact raw pair decoding,
and literal primitive-recursive code for both legality and comparison.
Its proof uses the intrinsic finite-cut well-foundedness theorem.

These instances verify particular finite cut presentations; they do not
assert calibration of the union, semantic evaluation to a classical
Buchholz ordinal, nor a full ordinal analysis of a named object theory.

The named cut profiles expose explicit `Provides` dictionaries for the well-ordered and effective interfaces, with the positive finite index hypothesis.

## Complete countable finite-index union

[FiniteUnion.lean](OrdinalAnalysisAdaptersParameterFree436/FiniteUnion.lean)
supplies the actual countable union below D₁0, allowing arbitrary finite
indices in legal arguments. Its numerical code order is well-founded,
with exact PR legality and comparison, an order isomorphism to the
intrinsic syntax, and strictly increasing cofinal sequences at all
nonzero limit terms. The latter use effective code scanning, not the
original Buchholz fundamental-sequence convention. No semantic ψ₀(Ωω)
identification or whole-theory calibration is claimed.
