# Reading strategies for finite-order arithmetic

This adapter connects the theory-neutral exact reading-strategy rank results
to the actual finite-order arithmetic proof calculus. For each fixed sort
\(k\ge2\), as well as their finite-order union, the family
`OrdinalAnalysisAdaptersReadingFiniteOrder436.StockReadingSpectrum.Certified` consists of literal accepted
well-order proofs together with well-orders on the standard natural numbers.

* `finiteSpectra` and `unionSpectra`: exact batch and single-query rank
  spectra, respectively `[2, α)` and `[ω, α)`.
* `finiteCofinality` and `unionCofinality`: cofinal witnessed order types
  for which both optimal strategy ranks equal the order type.
* `proofOutputCofinality`: cofinal equality also for actual proof-output
  batch, single-query, and chronological strategies, with a sound
  cell-calculus and the listed local introduction rules.
* `WordOrdinal.numericType`: the exact order type of the length-first
  finite-word presentation is ω^ω.
* `FiniteOrderAnalysis.HenkinOrderClosure`, `HenkinNumericRecursion`,
  `HenkinOrderProduct`, and `HenkinWordOrder`: the literal source proofs
  used for the closure of the family. They do not depend on Mathlib.

The proof of certificate existence uses source-calculus completeness in
arbitrary Henkin models; it is not a primitive-recursive proof printer.
No identification with a particular choice of external ordinal notation
is assumed. The classical prime-vector notation remains in the separate
`reading-436` adapter.

Build with Lean 4.36.0 and `lake build`. The Mathlib dependency is pinned
by the manifest.
