import OriginalSeedRecoder.Transport.ReviewBridge
import OriginalSeedRecoder.Transport.PrinterKit

/-! Every course-of-values lookup is a bounded computation in the model.
    The induction is quantifier free with the desired index as parameter. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk
def frame (s : E) (n : M) := PRA.run (Q.advanceTable s) n Z

theorem frameZ (s : E) : frame s Z = (Z:M) := runZ _ _
theorem frameS (s : E) (n : M) : frame s (S n) =
    pairN (S (F (frame s n))) (consN (at1 s (frame s n)) (G (frame s n))) := by
  unfold frame
  rw [runS]
  conv => lhs;unfold at1 Q.advanceTable;simp only [pra_eval]
  rfl
theorem frameF (s : E) (n : M) : F (frame s n) = n := by
  refine Model.induction (fun i => F (frame s i) = i) (by unfold frame;pra_matrix) ?_ ?_ n
  · rw [frameZ,fstZ]
  · intro i h;rw [frameS,fstPair,h]

theorem current (s : E) (n : M) : at1 (Q.course s) n = at1 s (frame s n) := by
  conv => lhs;unfold at1 Q.course;simp only [pra_eval]
  rfl

theorem previous (s : E) (n i : M) (h : i <ₚ n) :
    Rows.slot (n ⊖ₚ S i) (G (frame s n)) = at1 (Q.course s) i := by
  refine Model.induction (fun m => i <ₚ m →
    Rows.slot (m ⊖ₚ S i) (G (frame s m)) = at1 (Q.course s) i)
    (by unfold Rows.slot Exec.getAt frame;pra_matrix) ?_ ?_ n h
  · intro bad;exact False.elim (notLT _ (leTrans bad (leZ i)))
  · intro m ih pos
    rw [frameS,sndPair,subSS]
    rcases ltOrEq (lePred pos) with lt|eq
    · rw [ltDiff lt,Rows.slotS];exact ih lt
    · rw [eq,subSelf,Rows.slotZ,current]

theorem back (s x : E) (n : M) (h : at1 x (frame s n) <ₚ n) :
    at1 (Q.backAt x) (frame s n) =
    at1 (Q.course s) (at1 x (frame s n)) := by
  conv => lhs;unfold at1 Q.backAt;rw [Exec.getAtE];simp only [pra_eval,frameF];rw [← subS]
  exact previous s n _ h

#print axioms previous
#print axioms back
end Aperture.PRA.Finite.Checker
