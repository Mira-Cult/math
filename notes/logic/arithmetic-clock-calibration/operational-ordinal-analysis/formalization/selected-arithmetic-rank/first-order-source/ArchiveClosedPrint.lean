import ArchiveNamedBridge
import ModeAcaSequent

/-! Closed numeric context with the two literal free predicate names. -/
set_option autoImplicit false
namespace Subclock.Deduction.Aca.Model
open Subclock.Deduction
open Subclock.Deduction.Model
open L2Logic.L2
open ArithmeticCalculusL2

def twoNames (x:Nat):Fin 2:=if x=0 then 0 else 1
def print0 (f:Formula 0 2):Form:=printF Fin.elim0 Fin.val f.val
def modern0 (f:Formula 0 2):Scoped.F 0 2:=modernF f.val

theorem print0Parity (f:Formula 0 2)(h:f.degree=0):
    Named.formula (fun _=>.zero) twoNames (print0 f)=(modern0 f).normalize := by
  apply printParity f.val h f.property Fin.elim0 Fin.val (fun _=>.zero) twoNames
  · intro i;exact i.elim0
  · intro i;exact i.elim0
  · intro i
    cases i using Fin.cases with
    | zero=>rfl
    | succ i=>cases i using Fin.cases with
      | zero=>rfl
      | succ i=>exact i.elim0

theorem modern0Raw (f:Formula 0 2):(modern0 f).raw=f.val.raw:=modernFRaw _
theorem print0Arith (f:Formula 0 2)(h:f.degree=0):IsArith (print0 f):=printArith f.val h _ _
theorem modernFlat {n r:Nat}(p:F n r)(e:p.setDegree=0):(modernF p).flat:=by
  unfold Scoped.F.flat
  rw [modernFRaw]
  induction p with
  | bot | eq | same | bit=>rfl
  | neg p ih=>exact ih (bumpZero e)
  | imp p q ih jh | and p q ih jh | or p q ih jh=>
    have h:=bumpZero e
    have hp:p.setDegree=0:=by omega
    have hq:q.setDegree=0:=by omega
    exact Bool.and_eq_true_iff.mpr ⟨ih hp,jh hq⟩
  | allN p ih | exN p ih=>exact ih (bumpZero e)
  | allR p | exR p=>simp [F.setDegree] at e

theorem modern0Flat (f:Formula 0 2)(h:f.degree=0):(modern0 f).flat:=modernFlat f.val h

#print axioms print0Parity
#print axioms modern0Flat
end Subclock.Deduction.Aca.Model
