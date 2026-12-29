import MarkerPadding
namespace Aperture.MarkerAddress.Model
open Aperture.PRA Bridge Code
open Aperture.PRA.Rows
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

theorem ckSamePrefix (I : Interface) (w v q j : X)
    (jw : j ≤ₚ width w) (jv : j ≤ₚ width v)
    (h : ∀ i, i <ₚ j → slot i w = slot i v) :
    ckAt I j w q = ckAt I j v q := by
  refine Model.induction (fun i => i ≤ₚ j → ckAt I i w q = ckAt I i v q)
    (by unfold LEq ckAt ckRun; pra_matrix) ?_ ?_ j (leR _)
  · intro _; simp [ckAt,ckRun,runZ,sndPair]
  · intro i ih hi
    have eq := ih (leTrans (leStep _) hi)
    have e (v : X) : ckAt I (S i) v q = G (at1 (checkStepPR I) (ckRun I i v q)) := by
      rw [ckAt,ckRun,runS]; rfl
    rw [e,e]
    by_cases h0 : ckAt I i w q = Z
    · rw [ckZeroStable I h0,ckZeroStable I (eq.symm.trans h0)]
      exact eq
    · have h1 : ckAt I i v q ≠ Z := by rw [← eq]; exact h0
      rw [ckRunSpec I _ _ _ h0,ckRunSpec I _ _ _ h1,
        splitDrop (leTrans hi jw),splitDrop (leTrans hi jv),ckCons I _ _ _ h0,ckCons I _ _ _ h1,
        sndPair,sndPair,h i hi,eq]

theorem validPrefix (I : Interface) (w v q : X)
    (h : ck I v q ≠ Z) (hw : width w ≤ₚ width v)
    (hp : ∀ i, i <ₚ width w → slot i w = slot i v) :
    ck I w q ≠ Z := by
  rw [ckWidth,ckSamePrefix I w v q (width w) (leR _) hw hp]
  exact ckPrefixLive I v q _ hw h

#print axioms validPrefix
end Aperture.MarkerAddress.Model
