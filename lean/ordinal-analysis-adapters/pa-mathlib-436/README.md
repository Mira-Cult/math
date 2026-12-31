# PAAnalysis ordinary-ordinal interpretation

This optional Mathlib adapter does not change the Std-only syntax or arithmetic coding of pa-analysis / pa-436.

- Interpretation interprets the original repeated-summand CNF RawE0 directly in Mathlib ordinals, proves exact comparison, injectivity and surjectivity below ε₀, and proves exact original addition.
- Notation packages an order isomorphism onto the entire ε₀ interval and every legal initial cut, including the ω^ω and finite ω-tower benchmarks. It verifies actual addition and ω-exponentiation via NotationOperation.
- Fundamental proves the original Buchholz–Wainer fundamental sequences are strictly increasing and cofinal at genuine nonzero limits, and restricts the sequences to each initial cut.

These are notation and operation results, not new object-theory proof normalization or calibration claims.

- [CutElimination.lean](OrdinalAnalysisAdaptersPAMathlib436/CutElimination.lean)
  verifies that the actual normed cut-elimination operation with input
  height below tower(m) and cut rank r terminates with a cut-free proof
  of height below tower(m+r); the proof-existence capability is indexed
  by those precise bounds, not asserted for a syntactic IΣ_n fragment.
