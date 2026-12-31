# Classical Veblen notation adapter

[Notation.lean](OrdinalAnalysisAdaptersVeblen436/Notation.lean) supplies
the actual `WellOrderedNotation`, decision operations, full order
isomorphism onto the interval below Γ₀ and symbolic addition/Veblen
operation contracts, using the independent [Veblen syntax library](../../veblen-ordinals/).
`atr0Profile` selects this conventional benchmark. This does not
assert a new object-ATR₀ proof reduction or literal numerical ABI.

Build with Lean 4.36.0 and Mathlib v4.36.0: `lake build`.
