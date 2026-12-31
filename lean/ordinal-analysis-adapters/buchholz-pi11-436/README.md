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

## Literal finite proof transfer

NamedProof implements the reusable capture-safe natural-deduction to
named-variable Hilbert proof translation, with a deterministic formula
generator. NamedAtoms instantiates its syntax contract using the
finite-ID arithmetic ABI's actual primitive-recursive graph programs.
The distinguished equality, successor and natural-order tags have
direct object-arithmetic branches. TraceTransfer transports the actual
retained finite proof trace, not its semantic reader interpretation.

RowLeaves, LogicLeaves, TaggedLeaves, EqualityLeaves and NatLeaves
derive the actual row closure and leastness, classical propositional
logic, relational arithmetic induction, equality transport and the
natural-order zero/successor split leaves.

FiniteCutTransfer.cutFormulaOfResidual (namespace
ParameterFreeReaders.ObjectID.Named) discharges the whole finite row
bank in the original Pi11-CA0 Hilbert calculus when supplied literal
proofs of the exact residual arithmetic roster, computed by
cutResidual. This is a proof-transfer endpoint, not an unconditional
fixed-cut well-ordering theorem: the remaining arithmetic instances
must be proved in the object language, even though their standard-
model truth and reader realization are already checked. No true
universal formula is licensed as a new object axiom.

TemplateParity proves the exact indexed semantics of the hygienic
simultaneous substitution and injective binder renaming. CutParity's
cutFormulaExact identifies the final literal target formula with
progressive-subset induction on the precise primitive-recursively
coded finite Buchholz cut, for any indexed set roster. In particular
the target is not a surrogate rank or proof-listing order. The
remaining object arithmetic proof obligations are unchanged.
