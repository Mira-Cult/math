# Prime-product presentation of ω^ω

A second independent classical notation for ω^ω. `PrimeVector.lean` instantiates the numeric interface of `ordinal-analysis`, using the actual prime exponent construction in `ordinal-analysis-mathlib`. The order is well-founded and has type exactly ω^ω.

`compareCodeExists` proves the existence of a literal PR comparison program; `effectiveFromCode` builds the exact typed comparison dictionary from any such supplied code. `vectorEffective` is a classical choice of a certified program, not an executable proof-to-code extractor. This is a notation benchmark rather than a calibration theorem for a named object-level theory.

Lean 4.36.0. Build with `lake build`.

