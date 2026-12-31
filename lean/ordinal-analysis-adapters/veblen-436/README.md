# Classical Veblen notation adapter

[Notation.lean](OrdinalAnalysisAdaptersVeblen436/Notation.lean) supplies
the actual `WellOrderedNotation`, decision operations, full order
isomorphism onto the interval below Γ₀ and symbolic addition/Veblen
operation contracts, using the independent [Veblen syntax library](../../veblen-ordinals/).
`atr0Profile` selects this conventional benchmark. [Effective.lean](OrdinalAnalysisAdaptersVeblen436/Effective.lean) adds the
fully verified literal PR ternary syntax codec and `EffectiveWellOrderedNotation`
instance. This does not assert a new object-ATR₀ proof reduction.

Build with Lean 4.36.0 and Mathlib v4.36.0: `lake build`.

`Fundamental` realizes the nonzero-limit predicate, increasing cofinal
sequences of all genuine limits, and ordinal successor. It also exposes
the cofinal family of initial segments below successive terms in the
canonical Γ₀ tower, and exact numeral-ABI computations for the original
addition and Veblen operations, tower and limit approximants. These
are verified notation and operation capabilities; proof-theoretic
calibration in the named object theory ATR₀ remains separate.
