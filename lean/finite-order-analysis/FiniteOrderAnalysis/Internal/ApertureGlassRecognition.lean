import Lean.Meta.Tactic.Simp.RegisterCommand
import GradedClocks.Internal.AperturePrimitive
import GradedClocks.Internal.ApertureBatch
import GradedClocks.Internal.AperturePointers
import GradedClocks.Internal.AperturePR
import GradedClocks.Internal.ApertureBridge
import GradedClocks.Internal.ApertureKBAdapter
import GradedClocks.Internal.ApertureHistoryAdapter
import GradedClocks.Internal.ApertureCompare
import GradedClocks.Internal.ApertureRecognizer
import GradedClocks.Internal.ApertureNumeric
import GradedClocks.Internal.ApertureLinkCode
import GradedClocks.Internal.ApertureGradedRank
import GradedClocks.Internal.ApertureGradedLinkCode
import GradedClocks.Internal.ApertureGradedBoxCode
import GradedClocks.Internal.ApertureGradedStateCode
import GradedClocks.Internal.ApertureGradedFaces
import GradedClocks.Internal.ApertureGradedWireCode
import GradedClocks.Internal.ApertureGradedTransition
import GradedClocks.Internal.ApertureOrder
import GradedClocks.Internal.ApertureGradedRecognizer
import GradedClocks.Internal.ApertureWideMap
import GradedClocks.Internal.ApertureWideStep
import GradedClocks.Internal.ApertureWideKernel
import GradedClocks.Internal.ApertureWideProgram
import FiniteOrderAnalysis.Internal.AperturePaneMachine

/-! The selector reuses its first, arbitrary model digit at every transition. -/
namespace Aperture.Names.Mixed.Numerics.Glass
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat} {B : Base}
open scoped Classical

def valid (F : Nat) (w : Q B) := one (Graded.Wide.legalCode F) w ≠ 0
def less (F : Nat) (y x : Q B) := two (Graded.Wide.program F) y x = S 0

variable {F : Nat} {y x : Q B}

theorem seenValid {Y : Type} {a : Y → Assign.Map} {f : Y → Q B}
    (F : Nat) (h : Rich a) (u : Term a f) :
    Form B.table a (fun y => valid F (f y)) :=
  Form.neg (same (Term.one (Graded.Wide.legalCode F) u) (Term.fixed h 0))

def start (d : Q B) := S (encode d (numeral B Graded.Code.initial))

theorem valid_at (F : Nat) (d w : Q B) :
    valid F (push d w) ↔ finish (Graded.Wide.kernel F) w (start d) ≠ 0 := by
  rw [valid,one,Graded.Wide.legalCode,choose,evProj,slot0,ite_eq_right (push_ne _ _),
    Graded.Wide.accept,evOne,live,evTwo]
  simp only [evPair,evInc,evHd,evTl,evConst,evProj,slot0,head_push,tail_push]
  change (if finish (Graded.Wide.kernel F) w (start d)=0 then 0 else S 0) ≠ 0 ↔ _
  by_cases e : finish (Graded.Wide.kernel F) w (start d)=0 <;> simp [e,S_ne_zero]

theorem check (F : Nat) (y x : Q B) :
    two (Graded.Wide.program F) y x =
      if one (Graded.Wide.legalCode F) y = 0 then
        if one (Graded.Wide.legalCode F) x = 0 then
          if y<x then S 0 else 0
        else S 0
      else if one (Graded.Wide.legalCode F) x = 0 then 0 else two Code.compareWords y x := by
  unfold two Graded.Wide.program
  simp only [choose,evOne,evInc,evProj,evZero,ltIf,slot0,slot1]

theorem less_valid (u : valid F y) (v : valid F x) :
    less F y x ↔ lex y x := by
  rw [less,check,ite_eq_right u,ite_eq_right v]; rfl

theorem invalid_down (v : ¬valid F x) (l : less F y x) : ¬valid F y := by
  intro h
  have a := Classical.byContradiction v
  rw [less,check,ite_eq_right h,ite_eq_left a] at l
  exact S_ne_zero _ l.symm

theorem less_invalid (u : ¬valid F y) (v : ¬valid F x) :
    less F y x ↔ y < x := by
  rw [less,check,ite_eq_left (Classical.byContradiction u),ite_eq_left (Classical.byContradiction v)]
  by_cases l : y<x <;> simp [l,Ne.symm (S_ne_zero (0 : Q B))]

theorem earlier_iff {M : Henkin (vmax+3)} (F : Nat) (y x : NumTm) :
    Basal.Earlier M (Graded.Wide.program F) y x ↔ less F (BasalColours.val M y) (BasalColours.val M x) :=
  relation_iff (BasalColours.model M) _ _ _

end
end Aperture.Names.Mixed.Numerics.Glass
