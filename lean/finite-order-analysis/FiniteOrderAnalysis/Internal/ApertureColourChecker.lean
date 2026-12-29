import FiniteOrderAnalysis.Internal.ApertureDiagramAdvance
import GradedClocks.Internal.ApertureGradedRecognizer

/-! Internal bare launch and exact priorities in the actual comparison program. Invalid codes precede valid ones. -/
namespace Aperture.Names.Mixed.Numerics.SharedColours
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat}
variable {B : Base} {m n : Nat}

open scoped Classical

def valid (F : Nat) (d : Nat) (w : Q B) := one (Graded.Code.legalCode F d) w ≠ 0
def less (F : Nat) (d : Nat) (y x : Q B) := two (Graded.Code.program F d) y x = S 0

variable {F : Nat} {d : Nat} {y x : Q B}

theorem seenValid {Y : Type} {a : Y → Assign.Map} {f : Y → Q B}
    (F : Nat) (d : Nat) (h : Rich a) (u : Term a f) :
    Form B.table a (fun y => valid F d (f y)) :=
  Form.neg (same (Term.one (Graded.Code.legalCode F d) u) (Term.fixed h 0))

def start (B : Base) := S (numeral B Graded.Code.initial)

theorem legal (F d : Nat) (w : Q B) :
    one (Graded.Code.legalCode F d) w=0 ↔ finish (Graded.Code.transitionCode F d) w (start B)=0 := by
  rw [one,Graded.Code.legalCode,evOne,live,evTwo,evPair,evConst,evProj,slot0]
  change (if finish (Graded.Code.transitionCode F d) w (start B)=0 then 0 else S 0) = 0 ↔ _
  by_cases e : finish (Graded.Code.transitionCode F d) w (start B)=0 <;> simp [e,S_ne_zero]

theorem valid_at (F d : Nat) (w : Q B) :
    valid F d w ↔ finish (Graded.Code.transitionCode F d) w (start B) ≠ 0 :=
  not_congr (legal _ _ _)

theorem check (F : Nat) (d : Nat) (y x : Q B) :
    two (Graded.Code.program F d) y x =
      if one (Graded.Code.legalCode F d) y = 0 then
        if one (Graded.Code.legalCode F d) x = 0 then
          if y<x then S 0 else 0
        else S 0
      else if one (Graded.Code.legalCode F d) x = 0 then 0 else two Code.compareWords y x := by
  unfold two Graded.Code.program
  simp only [choose,evOne,evInc,evProj,evZero,ltIf,slot0,slot1]

theorem less_valid (u : valid F d y) (v : valid F d x) :
    less F d y x ↔ lex y x := by
  rw [less,check,ite_eq_right u,ite_eq_right v]; rfl

theorem invalid_down (v : ¬valid F d x) (l : less F d y x) : ¬valid F d y := by
  intro h
  have a := Classical.byContradiction v
  rw [less,check,ite_eq_right h,ite_eq_left a] at l
  exact S_ne_zero _ l.symm

theorem less_invalid (u : ¬valid F d y) (v : ¬valid F d x) :
    less F d y x ↔ y < x := by
  rw [less,check,ite_eq_left (Classical.byContradiction u),ite_eq_left (Classical.byContradiction v)]
  by_cases l : y<x <;> simp [l,Ne.symm (S_ne_zero (0 : Q B))]

end
end Aperture.Names.Mixed.Numerics.SharedColours
