# Literal finite Buchholz accessibility banks in Π¹₁-CA₀

This optional adapter combines the existing L2Logic.Pi11AccessibilityPR
Hilbert proofs with the actual primitive-recursive legality, comparison and
generator predicates of ParameterFreeReadersCoding.BuchholzLegality.
It has no Mathlib dependency.

* ParameterFreeReaders.ObjectID.Pi11.rowDerives i constructs the literal
  existential closure/leastness theorem for the ith row.
* bankDerives n derives the existential bank of all rows of index below n.
  Earlier rows are set parameters of later guards; each witness is fresh
  in all preceding assumptions. The same finite metatheoretic construction
  works for every external n, without a uniform object-level truth predicate.
* guardFormulaExact, predecessorGuardFormulaExact, edgeFormulaExact
  identify the actual compiled formulas with the conventional Buchholz
  predicates on decoded natural codes, under indexed set semantics.

These are source-calculus accessibility-row theorems, not yet the entire
literal Π¹₁-CA₀ finite-cut well-ordering proof. That further theorem needs
the finite-cut induction proof and arithmetic structural facts translated
into the same object calculus.

Build with Lean 4.36.0 using lake build.
