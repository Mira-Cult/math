import PRALogic.ModelAutomation.PackedInduction
import PRAL2BridgeMathlib436.LiteralArithmeticRows

/-! Quotient and remainder laws for the actual primitive recursive arithmetic,
valid in every PRA model including nonstandard inputs. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.Packed
open Bridge Code Rows
open scoped Aperture.PRA.Packed
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def quotientProgram : PR 2 := .recN .zero
  (eqIf (inc (two remainder (.proj 1) (.proj 2))) (.proj 2) (inc (.proj 0)) (.proj 0))

theorem runQuotient (a b:Nat) : test quotientProgram a b=a/b := by
  induction a with
  | zero=>simp [quotientProgram,test,PR.eval,cons]
  | succ a ih=>
    change (eqIf (inc (two remainder (.proj 1) (.proj 2))) (.proj 2) (inc (.proj 0)) (.proj 0) : PR 3).eval
      (cons (test quotientProgram a b) (cons a (cons b Fin.elim0))) = _
    rw [runEq,runInc,runTwo,runRem,runInc,ih]
    change (if a%b+1=b then a/b+1 else a/b)=_
    cases b with
    | zero=>simp
    | succ b=>
      have h:=Nat.div_add_mod a (b+1)
      have lt:=Nat.mod_lt a (Nat.succ_pos b)
      change a % (b+1)<b+1 at lt
      split
      · rename_i e
        change a % (b+1)+1=b+1 at e
        symm
        apply Nat.div_eq_of_lt_le
        · rw [Nat.succ_mul,Nat.mul_comm (a/(b+1))];omega
        · rw [Nat.succ_mul,Nat.succ_mul,Nat.mul_comm (a/(b+1))];omega
      · rename_i e
        change a % (b+1)+1≠b+1 at e
        symm
        apply Nat.div_eq_of_lt_le
        · rw [Nat.mul_comm (a/(b+1))];omega
        · rw [Nat.succ_mul,Nat.mul_comm (a/(b+1))];omega

def remM (a b:M):= at2 remainder a b
def quotM (a b:M):= at2 quotientProgram a b

theorem remZero (b:M):remM Z b=Z:=by unfold remM at2 remainder;rw [Equations.recZ,Equations.zero]
theorem quotZero (b:M):quotM Z b=Z:=by unfold quotM at2 quotientProgram;rw [Equations.recZ,Equations.zero]
theorem remSucc (a b:M) : remM (S a) b = if S (remM a b)=b then Z else S (remM a b) := by
  unfold remM at2 remainder
  rw [Equations.recS,eqIfE',incE]
  simp only [Equations.proj,Equations.zero, push,Fin.cases_zero,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,Fin.cases_succ]
theorem quotSucc (a b:M):quotM (S a) b=if S (remM a b)=b then S (quotM a b) else quotM a b := by
  unfold quotM remM at2 quotientProgram
  rw [Equations.recS,eqIfE',incE,twoE,incE]
  simp only [Equations.proj,push,Fin.cases_zero,show (1:Fin 3)=Fin.succ 0 by rfl,
    show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,Fin.cases_succ]
  rfl

theorem remBound (a b:M) (nz:b≠Z) : remM a b<ₚb := by
  refine Model.induction (fun i=>remM i b<ₚb) (by unfold remM LTh LEq;pra_matrix) ?_ ?_ a
  · rw [remZero,←pos nz];exact leSucc (leZ _)
  · intro i ih
    rw [remSucc]
    by_cases e:S (remM i b)=b
    · rw [ite_eq_left e,←pos nz];exact leSucc (leZ _)
    · rw [ite_eq_right e]
      exact (ltOrEq ih).resolve_right e

theorem quotRem (a b:M) : timesM (quotM a b) b ⊕ₚ remM a b=a := by
  refine Model.induction (fun i=>timesM (quotM i b) b⊕ₚremM i b=i)
    (by unfold timesM quotM remM;pra_matrix) ?_ ?_ a
  · rw [quotZero,remZero,timesMZero,addZ]
  · intro i ih
    rw [quotSucc,remSucc]
    by_cases e:S (remM i b)=b
    · rw [ite_eq_left e,timesMSucc,ite_eq_left e,addZ]
      calc
        timesM (quotM i b) b ⊕ₚ b = timesM (quotM i b) b ⊕ₚ S (remM i b) := congrArg (fun z=>timesM (quotM i b) b⊕ₚz) e.symm
        _ = S i := by rw [addS,ih]
    · rw [ite_eq_right e,ite_eq_right e,addS,ih]

#print axioms runQuotient
#print axioms remBound
#print axioms quotRem
end Aperture.PRA.Packed
