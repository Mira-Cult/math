import FiniteOrderAnalysis.Internal.ApertureDiagramOrderRules

/-! One-edge simulation via the entire accepted suffix language. No global termination premise occurs here. -/
namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

variable {F : Code.Family} {d n : Nat} {w v i x k : Q B}

def active (F : Code.Family) (d n : Nat) (w x k : Q B) :=
  ∀ t, valid F d (cat w t) ↔ finish (F n).code t (S (encode x k)) ≠ 0

def link (F : Code.Family) (n : Nat) (x k y l : Q B) :=
  ∃ i, two (F n).code (encode x k) i = S (encode y l)

theorem unfold_active (h : active F d n w x k) (i t : Q B) :
    valid F d (cat (snoc w i) t) ↔ finish (F n).code t (two (F n).code (encode x k) i) ≠ 0 := by
  rw [snoc_cat,h,finish_push]

theorem propagate (h : active F d n w x k) (e : edge F d w i v) :
    ∃ y l, link F n x k y l ∧ active F d n v y l := by
  obtain ⟨rfl,c,u,t,rfl⟩ := e
  have f := (unfold_active h i t).mp u
  rcases split (two (F n).code (encode x k) i) with eq|⟨s,eq⟩
  · rw [eq,finish_failed] at f; exact (f rfl).elim
  · have g := eq.trans (congrArg S (encoded s).symm)
    refine ⟨_,_,⟨i,g⟩,fun t => ?_⟩
    rw [unfold_active h,g]

theorem seenActive {Y : Type} {a : Y → Assign.Map} {f g h : Y → Q B}
    (F : Code.Family) (d n : Nat) (p : Rich a)
    (u : Term a f) (v : Term a g) (z : Term a h) :
    Form B.table a (fun y => active F d n (f y) (g y) (h y)) := by
  unfold active
  apply allQ
  have l := seenValid F d (p.next .nat) (Term.cat (p.next .nat) u.old (Term.here B _))
  have r := Form.neg (same (Term.finish (F n).code (Term.here B _)
    (v.old.encode z.old).next) (Term.fixed (p.next .nat) 0))
  exact ((l.arr r).conj (r.arr l)).iffOf fun _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

def header (F : Code.Family) (d n : Nat) (w : Q B) :=
  ∀ t, valid F d (cat w t) ↔ valid F n t

theorem topHeader (F : Code.Family) (d : Nat) : header F d d (0 : Q B) :=
  fun t => by rw [cat_zero]

theorem stageZero (h : header F d 0 w) (a : S (encode x k) = start B (F 0)) :
    active F d 0 w x k := by
  intro t; rw [h,a,valid_zero]

theorem descend (h : header F d (n+1) w) (e : edge F d w i v)
    (a : S (encode x k) = start B (F (n+1))) :
    (i=0 ∧ header F d n v) ∨ (i≠0 ∧ active F d (n+1) v x k) := by
  rw [e.1]
  by_cases z : i=0
  · refine Or.inl ⟨z,fun t => ?_⟩
    rw [snoc_cat,h,valid_push,ite_eq_left z]
  · refine Or.inr ⟨z,fun t => ?_⟩
    rw [snoc_cat,h,valid_push,ite_eq_right z,a]

end
end Aperture.Names.Mixed.Numerics
