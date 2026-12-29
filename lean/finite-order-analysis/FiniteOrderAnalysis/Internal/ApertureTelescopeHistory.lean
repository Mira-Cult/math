import FiniteOrderAnalysis.Internal.ApertureTelescopeCone

/-! A state is followed by exactly its accepted suffixes at the original width. -/
namespace Aperture.Names.Mixed.Numerics.Telescope
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat} {B : Base}
open scoped Classical


variable {F : Nat} {d w i v x k : Q B}

def active (F : Nat) (d w x k : Q B) :=
  ∀ t, valid F (cat w t) ↔
    finish (Graded.Wide.kernel F) t (S (encode d (encode x k))) ≠ 0

theorem unfold_active (h : active F d w x k) (i t : Q B) :
    valid F (cat (snoc w i) t) ↔ finish (Graded.Wide.kernel F) t
      (Width.Machine.carry d (Width.Machine.step F d x k i)) ≠ 0 := by
  rw [snoc_cat,h,finish_push,Width.Machine.transition]

theorem propagate (h : active F d w x k) (e : edge F w i v) :
    ∃ y l, Width.Machine.step F d x k i = S (encode y l) ∧ active F d v y l := by
  obtain ⟨rfl,c,u,t,rfl⟩ := e
  have f := (unfold_active h i t).mp u
  rcases split (Width.Machine.step F d x k i) with eq|⟨s,eq⟩
  · rw [eq,Width.Machine.carryZero,finish_failed] at f; exact (f rfl).elim
  · have g := eq.trans (congrArg S (encoded s).symm)
    refine ⟨_,_,g,fun t => ?_⟩
    rw [unfold_active h,g,Width.Machine.carrySucc]

theorem seenActive {Y : Type} {a : Y → Assign.Map} {f g h : Y → Q B}
    (F : Nat) (d : Q B) (p : Rich a)
    (u : Term a f) (v : Term a g) (z : Term a h) :
    Form B.table a (fun y => active F d (f y) (g y) (h y)) := by
  unfold active
  apply allQ
  have l := seenValid F (p.next .nat) (Term.cat (p.next .nat) u.old (Term.here B _))
  have r := Form.neg (same (Term.finish (Graded.Wide.kernel F) (Term.here B _)
    ((Term.fixed (p.next .nat) d).encode (v.old.encode z.old)).next) (Term.fixed (p.next .nat) 0))
  exact ((l.arr r).conj (r.arr l)).iffOf fun _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩


end
end Aperture.Names.Mixed.Numerics.Telescope
