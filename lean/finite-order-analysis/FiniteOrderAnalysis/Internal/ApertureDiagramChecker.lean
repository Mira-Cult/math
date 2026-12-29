import FiniteOrderAnalysis.Internal.ApertureDiagramAdvance

/-! Internal header recognition and exact priorities in the actual comparison program. Invalid codes precede valid ones. -/
namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

def valid (F : Code.Family) (d : Nat) (w : Q B) := one (Code.acceptCode F d) w ≠ 0
def less (F : Code.Family) (d : Nat) (y x : Q B) := two (Code.checkerCode F d) y x = S 0

variable {F : Code.Family} {d : Nat} {y x : Q B}

theorem seenValid {Y : Type} {a : Y → Assign.Map} {f : Y → Q B}
    (F : Code.Family) (d : Nat) (h : Rich a) (u : Term a f) :
    Form B.table a (fun y => valid F d (f y)) :=
  Form.neg (same (Term.one (Code.acceptCode F d) u) (Term.fixed h 0))

theorem valid_zero (F : Code.Family) (w : Q B) :
    valid F 0 w ↔ finish (F 0).code w (start B (F 0)) ≠ 0 :=
  not_congr (legal _ _)

theorem valid_push (F : Code.Family) (d : Nat) (i w : Q B) :
    valid F (d+1) (push i w) ↔
    if i=0 then valid F d w else finish (F (d+1)).code w (start B (F (d+1))) ≠ 0 := by
  unfold valid one
  rw [Code.acceptCode]
  simp only [choose,evHd,evTl,evOne,evProj,slot0,push_ne,ite_false,head_push,tail_push]
  by_cases e : i=0
  · rw [ite_eq_left e,ite_eq_left e]; rfl
  · rw [ite_eq_right e,ite_eq_right e]
    exact not_congr (legal _ _)

theorem check (F : Code.Family) (d : Nat) (y x : Q B) :
    two (Code.checkerCode F d) y x =
      if one (Code.acceptCode F d) y = 0 then
        if one (Code.acceptCode F d) x = 0 then
          if y<x then S 0 else 0
        else S 0
      else if one (Code.acceptCode F d) x = 0 then 0 else two Code.compareWords y x := by
  unfold two Code.checkerCode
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
end Aperture.Names.Mixed.Numerics
