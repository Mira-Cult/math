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
acceptance. Conditional `ForwardPlumbing` is only the logical composition
interface, not an unconditional forward reflection reduction.
