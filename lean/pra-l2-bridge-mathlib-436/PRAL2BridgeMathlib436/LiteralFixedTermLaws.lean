import PRAL2BridgeMathlib436.LiteralFixedSyntaxModel
import PRAL2BridgeMathlib436.LiteralMultiplicationGraph

/-! Readback of the original fixed term-code evaluator in arbitrary PRA models. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.Arithmetized PALogic.Spec.PA Aperture.Bridge Aperture.Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic

def fixedEval {m : Nat} (a : PR m) (t : PALogic.Spec.PA.Term) := termEvalPR a (constant (termCode t))

theorem fixedEvalVar {M : Type} [Ops M] [Model M] {m : Nat} (a : PR m) (x : Nat) (xs : Fin m→M) :
    eval (fixedEval a (.var x)) xs=eval (lookupPR a (constant x)) xs := by
  simp only [fixedEval,termEvalPR,twoE,constE,termCode,litCodeOne,lookupPR]
  exact termEvalVar _ _

theorem fixedEvalZero {M : Type} [Ops M] [Model M] {m : Nat} (a : PR m) (xs : Fin m→M) :
    eval (fixedEval a .zero) xs=eval (.zero : PR m) xs := by
  simp only [fixedEval,termEvalPR,twoE,constE,termCode,litCodeOne,Equations.zero]
  exact termEvalZero _

theorem fixedEvalSucc {M : Type} [Ops M] [Model M] {m : Nat} (a : PR m) (t : PALogic.Spec.PA.Term) (xs : Fin m→M) :
    eval (fixedEval a (.succ t)) xs=eval (inc (fixedEval a t)) xs := by
  simp only [fixedEval,termEvalPR,twoE,constE,termCode,litCodeOne,incE]
  exact termEvalSucc _ _

theorem fixedEvalAdd {M : Type} [Ops M] [Model M] {m : Nat} (a : PR m) (t u : PALogic.Spec.PA.Term) (xs : Fin m→M) :
    eval (fixedEval a (.add t u)) xs=eval (add (fixedEval a t) (fixedEval a u)) xs := by
  simp only [fixedEval,termEvalPR,twoE,constE,termCode,litCodeTwo,addE]
  exact termEvalAdd _ _ _

theorem fixedEvalMul {M : Type} [Ops M] [Model M] {m : Nat} (a : PR m) (t u : PALogic.Spec.PA.Term) (xs : Fin m→M) :
    eval (fixedEval a (.mul t u)) xs=eval (two timesPR (fixedEval a t) (fixedEval a u)) xs := by
  simp only [fixedEval,termEvalPR,twoE,constE,termCode,litCodeTwo]
  exact termEvalMul _ _ _

#print axioms fixedEvalMul
end L2Logic.CodedOmega.Literal.L2Transfer
