# Arithmetic Henkin diagrams in the original ACA₀ calculus

This package is separate from the clock machines. It constructs a canonical
number model from a consistent finite context in the original contextual
ACA₀ Hilbert calculus, using the actual formula enumeration, equality rules,
numeric quantifier witnesses, and induction rules. Extra axioms are
parameterized by the original predicate `T`. It does not assume a full
second-order satisfaction model or introduce a new proof checker.

* `ArithmeticHenkin.Saturation`: consistency-preserving enumeration of actual
  formulas and fresh numerical witness names; `Seed.diagram` is saturated.
* `ArithmeticHenkin.CanonicalNumberQuotient`: quotient of numerical terms by
  diagram equality. `evalGraphHas` is exact for the original primitive
  recursive graph formulas, and `numberEquations` proves the complete
  primitive recursion equations in the quotient.
* `ArithmeticHenkin.CanonicalPRAFormulaTruth`,
  `ArithmeticHenkin.CanonicalPRAInduction`: truth of the original PRA
  quantifier-free syntax, actual source induction, and `numberModel`,
  the complete arbitrary-model PRA interface on the quotient.
* `ArithmeticHenkin.RelationInductionAxiom`: the original source proof of
  induction for an arbitrary compiled arithmetic relation, with all
  parameter and fresh-name conditions discharged.

All proofs are ordinary Lean theorem proofs, with only standard
`propext`, `Classical.choice`, and `Quot.sound` as applicable. No numerical
claim about an ordinal ceiling is included in this general logic library.
