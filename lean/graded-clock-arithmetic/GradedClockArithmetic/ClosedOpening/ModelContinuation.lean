import GradedClockArithmetic.ClosedOpening.ModelStep
import GradedClockArithmetic.ClosedOpening.ModelCertificate

/-! Local closure of the literal decorated board in arithmetic models.
The candidate relation is an arbitrary fixed model relation; this
module does not posit or derive its well-foundedness. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.Physical
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Arithmetic Aperture.Graded.ArrowFloor.Model
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

def BoardClosed (n d : Nat) (P : M → M → Prop) :=
  ∀ x k, (∀ a, pays P (at2 (boardNextPR n d) (pairN x k) a)) → P x k

theorem boardDone (n d : Nat) (x a : M) :
    at2 (boardNextPR n d) (pairN x Z) a = Z := by
  unfold boardNextPR transitionPR at2
  rw [oneE,pairE,Equations.proj,Equations.proj]
  change at1 (runState _ _ _ _) (pairN (pairN x Z) a) = _
  unfold at1 runState
  rw [chooseE]
  simp only [clock_model,pra_eval,Aperture.PRA.push,Fin.cases_zero,fstPair,sndPair,condZ]
  rfl

theorem doneT {n d : Nat} {P : M → M → Prop} (C : BoardClosed n d P) (x : M) :
    P x Z := by
  apply C
  intro a y k e
  rw [boardDone] at e
  exact False.elim (Equations.nz _ e.symm)

theorem haltT {n d : Nat} {P : M → M → Prop} (C : BoardClosed n d P) :
    pays P (O:M) := by
  have e : (O:M) = out Z Z := by simp [O,out,pairN,addZ,triZ]
  rw [e]
  exact paysOut (doneT C _)

theorem operationT {n d : Nat} {P : M → M → Prop} (C : BoardClosed n d P)
    (x k op : M) (h : ∀ a, pays P (action n d x k op a)) : P x (consN op k) := by
  apply C
  intro a
  rw [step]
  exact h a

/-- Every arbitrary model answer produces precisely the protected
numeral in the original Ask continuation. -/
theorem askT {n d : Nat} {P : M → M → Prop} (C : BoardClosed n d P)
    (x k f : M)
    (h : ∀ a : M, P (protect (lit d) (frame 7 (pairN a O)))
      (put 3 (protect (lit d) f) (put 9 Z k))) :
    P x (put 10 f k) := by
  apply C
  intro a
  rw [ask]
  exact paysOut (h a)

/-- The number certificate introduced by Ask uses the arbitrary model
answer itself, not a bounded residue or standard numeral approximation. -/
theorem askCertificate {n d : Nat} (r x k f a : M) :
    ∃ t, FoldModel.certified n d
      (FoldModel.row Fold.numberBody r (protect (lit d) (frame 7 (pairN a O)))) t ∧
      at2 (boardNextPR n d) (pairN x (put 10 f k)) a =
        out (protect (lit d) (frame 7 (pairN a O)))
          (put 3 (protect (lit d) f) (put 9 Z k)) :=
  let ⟨t,h⟩ := FoldModel.protectedNumber n d r a
  ⟨t,h,ask _ _ _ _ _ _⟩

#print axioms boardDone
#print axioms askT
#print axioms askCertificate
end Aperture.Graded.Port.Numerical.Physical
