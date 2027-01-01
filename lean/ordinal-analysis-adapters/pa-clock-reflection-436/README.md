# Literal PA clock reflection (Lean 4.36)

The authored `LiteralDiagonal.remainingPR` stack code and the original PA
numeric checker and independent Sigma1 syntax/truth receipt checkers are
unchanged. `ReflectionFormula` names their exact literal quantified
reflection sentence. `PRALogic.Quantified` is a first-order logical shell
with only original `PRA.Object.Derives` arithmetic leaves; its `sound`
and `matrixExact` theorems are kernel checked. It introduces no quantified
induction axiom.

## Fixed-input baseline

`StackRankModel.rankMove` proves strict decrease and cut preservation in
every PRA model on the original raw CNF comparator, with no standard-code
assumption. `CNFFiniteTI.finiteTI` proves finite external cut induction
using actual first-order predicate syntax and full arithmetic induction.
`StackFiniteTermination.fixedInputHalts` combines them in every
full-induction model at each external numeral.
`StackReflectionBody.reflectedFiniteDerives` supplies the actual PA
Hilbert sentence with the original syntactic Sigma1 body and witness slot.
These external finite-cut results alone do not assert uniform internal
finite-cut well-ordering.

## Reverse reduction

`OrdinalAnalysis.PAReflection.Source.reverseReduction` proves the actual
quantified PRA implication from literal reflection to termination of the
authored stack. No semantic reflection or well-order premise is supplied.
`clockProofIndexAccepted` verifies the same primitive-recursive proof-index
code for every input of every arbitrary PRA model using the original PA
certificate checker. The compiler is a finite ordinal-jump proof iteration,
not proof search. The finite cutoff and every alpha-normalization binder
namespace are explicit primitive-recursive expressions.

For an executable compiler with supplied finite source certificates, use
`Templates`, `clockProofIndexWith`, and `clockProofIndexAcceptedWith`.
The three source certificates are independently typed schematic source
proof objects. `defaultTemplates` selects fixed finite proofs via
checked Henkin completeness, yielding a mathematical primitive-recursive
code but not a practical materialized/default executable certificate. The
default choice is separate from the executable explicit-data constructor.

The other modules implement the exact original-source formula guards,
receipt readback, numerical finite-cut iteration, and its proof of
acceptance. `ForwardPlumbing` is the reusable logical composition interface.

## Forward reduction and exact calibration

[`FullReflection.forward`](OrdinalAnalysisAdaptersPAClockReflection436/FullReflection.lean) is the unconditional literal quantified PRA implication in the other direction. The actual accepted PA source proof is converted to a proper signed preproof, then the original stack pays every normalized transition. The complete dispatcher handles all 19 original source tags, including finite induction and paired quantifier/substitution rules, with the actual numerical receipt, resource cap and ordinal endpoints proved in arbitrary PRA models. `forwardPrograms` establishes the primitive-recursive challenge and witness/receipt programs for the exact source matrix. The reduction assumes neither well-foundedness of an ordinal notation nor the truth of a source proof.

`FullReflection.objectReflection` and `FullReflection.reflection` instantiate the two common reflection capabilities. The first uses the separately checked quantified PRA certificate syntax, with reification by choice from derivability; it does not claim that a huge concrete default proof file has been serialized. The second gives the mathematical equivalence with uniform reflection for the exact independent canonical Σ₁ syntax and ordinary formula satisfaction. Both proof directions are statements of derivability, not proofs of reflection or totality themselves.
