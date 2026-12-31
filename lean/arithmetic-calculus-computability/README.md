# Arithmetic calculus computability

Optional Mathlib adapter for the original Stock finite-order source syntax and its actual numerical checker. The radix and pair code are those already used by the source proof parser; no alternative proof calculus is introduced.

* `CanonicalCoding`: canonical `Primcodable` instances for numbers, terms, formulas, sequents and proofs, using exact normalization programs.
* `Operations`: primitive-recursive inference in every context (including open contexts), formula lifting, substitution and well-formedness, and context push.

The interfaces use existing numeric proofs from `primitive-descent`; the new package is independent of the native query compiler.
