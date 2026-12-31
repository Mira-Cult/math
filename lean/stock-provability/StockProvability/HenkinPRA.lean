import FiniteOrderAnalysis.Internal.ApertureDiagramWord
import PRALogic.Model

/-! Exact bridge: the arbitrary Henkin numerical quotient of the original
Stock calculus carries the literal PRA model used by the new checker.
This identifies arithmetic-model evaluation and induction in the source Henkin quotient. -/
namespace Aperture.Names.Mixed.Numerics
open Aperture.Bridge
noncomputable section

instance henkinOps (B : Base) : Aperture.PRA.Ops (Q B) := ⟨eval B⟩

@[simp] theorem praZero (B : Base) : (Aperture.PRA.Z : Q B) = 0 := evZero _
@[simp] theorem praSucc (x : Q B) : Aperture.PRA.S x = S x := by
  change eval B .succ (Aperture.PRA.push x Fin.elim0) = S x
  rw [evSucc]
  rfl

theorem termBridge {B : Base} {f : Q B → Q B} (p : Aperture.PRA.Term f) :
    Term (ext .nat base) (fun y => f (lit B y.1)) := by
  induction p with
  | arg => exact Term.here B base
  | par x => exact Term.fixed (root.next _) x
  | call g hp ih =>
    exact Term.application g ih

theorem qfBridge {B : Base} {P : Q B → Prop} (p : Aperture.PRA.QF P) :
    Predicate B P := by
  induction p with
  | eq ha hb => exact same (termBridge ha) (termBridge hb)
  | bot =>
    have h : Form B.table (ext .nat base) (fun y => ¬ (lit B y.1 = lit B y.1)) :=
      Form.neg (same (Term.here B base) (Term.here B base))
    exact h.iffOf (fun _ => by simp)
  | imp _ _ ih ih' => exact Form.arr ih ih'
  | conj _ _ ih ih' => exact Form.conj ih ih'
  | disj _ _ ih ih' => exact Form.disj ih ih'

instance henkinModel (B : Base) : Aperture.PRA.Model (Q B) where
  nz x := by simp
  inj x y h := S_inj.mp (by simpa using h)
  zero a := by simp [Aperture.PRA.eval]
  proj i a := evProj i a
  comp f g a := evComp f g a
  recZ b r a := by
    rw [praZero]
    exact evBase b r a
  recS b r x a := by
    rw [praSucc]
    exact evStep b r x a
  induction p hp hz hs := by
    refine inductionQ (qfBridge hp) ?_ ?_
    · simpa using hz
    · intro i hi
      simpa using hs i hi

#print axioms henkinModel
end
end Aperture.Names.Mixed.Numerics
