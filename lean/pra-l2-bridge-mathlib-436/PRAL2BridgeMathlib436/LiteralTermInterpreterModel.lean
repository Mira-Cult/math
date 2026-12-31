import PRAL2BridgeMathlib436.LiteralFixedTermLaws
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.Arithmetized PALogic.Spec.PA Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
attribute [local irreducible] fixedEval

/-- Direct structural arithmetic term evaluation at the supplied
assignment. Its code is not the original evaluator; the model theorem
below proves their equality on every raw numeric assignment. -/
def termInterpreter {m : Nat} (a : PR m) : PALogic.Spec.PA.Term→PR m
  | .var i=>lookupPR a (constant i)
  | .zero=>.zero
  | .succ t=>inc (termInterpreter a t)
  | .add t u=>add (termInterpreter a t) (termInterpreter a u)
  | .mul t u=>two timesPR (termInterpreter a t) (termInterpreter a u)

theorem fixedEvalInterpreter {M : Type} [Ops M] [Model M] {m : Nat} (a : PR m) (t : PALogic.Spec.PA.Term) (xs : Fin m→M) :
    eval (fixedEval a t) xs=eval (termInterpreter a t) xs := by
  induction t with
  | var x=>exact fixedEvalVar a x xs
  | zero=>exact fixedEvalZero a xs
  | succ t ih=>rw [fixedEvalSucc,termInterpreter,incE,incE,ih]
  | add t u ih jh=>rw [fixedEvalAdd,termInterpreter,addE,addE,ih,jh]
  | mul t u ih jh=>rw [fixedEvalMul,termInterpreter,twoE,twoE,ih,jh]
#print axioms fixedEvalInterpreter
end L2Logic.CodedOmega.Literal.L2Transfer
