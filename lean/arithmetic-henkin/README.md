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


## Fixed-predicate arithmetic models and first-order completeness

The `DefinableSets` through `PAInductionExpansion` modules build the
definable-subset expansion of an arbitrary (not necessarily standard) PA
number model with two fixed unary predicate constants. They reify each
finite definability derivation in actual `L2.Form` numerical syntax with
free set names 0 and 1 only; odd parameter names and even bound names
provide explicit capture avoidance. `PAFormulaModel.expansion` shows
that induction in the actual two-predicate arithmetic formula schema
suffices for all these definable predicates, and `sourceSound` verifies
each original ACA0 source axiom and rule in the expansion.

`L2Logic.ACA0.FirstOrder` is a separate Hilbert proof predicate sharing
the actual named formula syntax and PA axioms. It has no set quantifier
rules or comprehension; the bound-number alpha conversion is admitted
as a derived syntactic renaming rule. `erase` removes opaque
set-quantified subformula atoms, with exact numerical substitution and
fresh-name laws. The saturation, numerical term quotient, finite
avoidance representative, structural truth, and source-induction model
proofs establish `FirstOrder.complete`: every arithmetical formula with
only the two free predicates, valid in every `PAFormulaModel`, has a
proof in this first-order Hilbert presentation. Thus the model theorem
is not a standard-number argument nor a claim about the full powerset.
Translation to a specific raw checker or ordinal compiler is a separate
adapter obligation.
