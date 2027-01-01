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

## Capture-guarded equivalence and logical proof composition

`PAAlphaProof` and `PAPropositionalProof` implement original-checker
proof-code composition for implication, contextual modus ponens,
negation/implication congruence, and universal lifting, for arbitrary
valid model formulas and checked input proofs. `PAModelSubSelf`,
`PAModelFreeRemoved`, `PAModelSafeInvariant`, and `PAAlphaInverse`
prove literal raw substitution laws in arbitrary PRA models using only
source-QF induction.

`PAAlphaGuarded.alphaGuardedBoth` verifies the two actual PR proof
constructors for a single universal-binder renaming. The assumptions
are distinct names, absence of the destination name as a free
variable, and both original checker capture guards on the input body.
The exact inverse substitution is derived, not assumed.

`PAAlphaNormalForm` gives a literal PR bottom-up normalized formula,
renaming each binder into a namespace reserved above the original
input, with the original local syntax height as its label. The actual
normalized syntax is valid and creates no free names in that reserved
namespace (`PAAlphaNormalValid`, `PAAlphaNormalFree`).
`PAAlphaProofCourse` computes the two original proof codes by a
second literal parametric course table. `PAAlphaNormalizationProof`
verifies that both are accepted by the original PA checker on all
arbitrary valid raw formula codes below the reserved namespace.
`PAAlphaTransport` selects a shared namespace above two input
formulas and produces a checked forward implication and modus ponens
transport whenever their computed normalized forms agree.
No proof search or semantic truth leaf is used.

This supplies the numerical alpha-equality check and proof-producing
transport on its positive instances. Completeness relative to another
alpha-equivalence representation and equality of particular ordinal
reflection templates are separate theorems; no uniform iterated
ordinal reflection proof is claimed.

## Logical-skeleton normalization

The additive `PALogicalSize` / `PALogicalAlpha*` variant assigns
reserved binder names by **logical skeleton size** rather than full
term height. This size is invariant under arbitrary numerical term
substitution. Its separately checked PR proof printer and transport
(`logicalAlphaTransportMPAtValid`) support an explicit common
namespace chosen above all intermediate source formulas.
`PALogicalAlphaSubstitution` verifies literal normalization/substitution
commutation; `PALogicalAlphaRename` verifies equality under a local
capture-safe binder renaming. `PALogicalAlphaFreeLow` proves low-name
free-variable absence preservation. The raw substitution calculus
also proves free-absence identity, rename composition, and generalized
free-slot composition (`PAModelSubComposeFree`).
