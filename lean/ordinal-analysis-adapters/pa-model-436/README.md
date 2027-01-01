# Actual PA syntax and proof constructors in arbitrary PRA models

This package verifies the literal primitive-recursive numerical syntax and source certificate index of the original PALogic Hilbert PA calculus (`PALogic.NumericCheck`). It supplies the exact row for all nineteen source constructors, primitive-recursive code-producing syntax and proof constructors preserving model-level validity/acceptance, dynamic substitution preservation by literal strong Boolean induction, variable/free/capture guard equations, and exact canonical numeral printing and safety. All source proof constructor correctness theorems hold in arbitrary PRA models. The optional adapter depends on the unchanged PA and PRA core packages; its shared indexed/parametric course adapters reuse existing model implementations.

This does **not** provide a uniform ordinal-cut source proof family, internal uniform reflection, or either quantified PRA reflection reduction. The row checks validate constructions; they do not prove that arbitrary accepted PA conclusions are true in PRA models.

## Literal specialization and model-safe predicate insertion

`PANumeralInstantiation`, `PAFixedInstantiation`, and
`PANumeralTuple` provide exact original-checker accepted proof-code
specialization of a universally quantified accepted theorem, including
arbitrary (possibly nonstandard) model numerals and fixed finite
tuples. Fixed certificates are supplied as actual accepted numeric
input, not found by proof search.

`PATermInstantiation` provides original arbitrary-term instantiation
under its checked capture guard, and guaranteed capture-safe
instantiation at a dynamically selected fresh variable above the
original formula code.

`StrongQFModel` proves a reusable strong induction theorem only for
source-QF predicates, by reifying them as PR Boolean tests with packed
parameters. `PAModelFresh`, `PAModelSubCompose`, and `PAModelGuards`
use that induction to prove exact substitutions, free-variable and
capture guards for arbitrary valid numeric model syntax. These are
used by the optional schematic PA proof compiler.
