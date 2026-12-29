import FiniteOrderAnalysis.Internal.ApertureColourSiblings

/-! One-edge simulation via the entire accepted suffix language. No global termination premise occurs here. -/
namespace Aperture.Names.Mixed.Numerics.SharedColours
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat}
variable {B : Base} {m n : Nat}

open scoped Classical

variable {F : Nat} {d : Nat} {w v i x k : Q B}

def active (F : Nat) (d : Nat) (w x k : Q B) :=
  ∀ t, valid F d (cat w t) ↔ finish (Graded.Code.transitionCode F d) t (S (encode x k)) ≠ 0

def link (F : Nat) (d : Nat) (x k y l : Q B) :=
  ∃ i, two (Graded.Code.transitionCode F d) (encode x k) i = S (encode y l)

theorem unfold_active (h : active F d w x k) (i t : Q B) :
    valid F d (cat (snoc w i) t) ↔ finish (Graded.Code.transitionCode F d) t (two (Graded.Code.transitionCode F d) (encode x k) i) ≠ 0 := by
  rw [snoc_cat,h,finish_push]

theorem propagate (h : active F d w x k) (e : edge F d w i v) :
    ∃ y l, link F d x k y l ∧ active F d v y l := by
  obtain ⟨rfl,c,u,t,rfl⟩ := e
  have f := (unfold_active h i t).mp u
  rcases split (two (Graded.Code.transitionCode F d) (encode x k) i) with eq|⟨s,eq⟩
  · rw [eq,finish_failed] at f; exact (f rfl).elim
  · have g := eq.trans (congrArg S (encoded s).symm)
    refine ⟨_,_,⟨i,g⟩,fun t => ?_⟩
    rw [unfold_active h,g]

theorem seenActive {Y : Type} {a : Y → Assign.Map} {f g h : Y → Q B}
    (F : Nat) (d : Nat) (p : Rich a)
    (u : Term a f) (v : Term a g) (z : Term a h) :
    Form B.table a (fun y => active F d (f y) (g y) (h y)) := by
  unfold active
  apply allQ
  have l := seenValid F d (p.next .nat) (Term.cat (p.next .nat) u.old (Term.here B _))
  have r := Form.neg (same (Term.finish (Graded.Code.transitionCode F d) (Term.here B _)
    (v.old.encode z.old).next) (Term.fixed (p.next .nat) 0))
  exact ((l.arr r).conj (r.arr l)).iffOf fun _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

end
end Aperture.Names.Mixed.Numerics.SharedColours
