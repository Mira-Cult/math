import MarkerPathSound

/-! Canonical receipt uniqueness inside an arbitrary PRA model.
This is needed for extracting an actual branch, not merely a branch
of projected index-words. -/
namespace Aperture.MarkerAddress.Model
open Aperture.PRA Bridge Code
open Aperture.PRA.Rows
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

def leastM (I : Interface) (c q i : X) := at3 (leastPR I) c q i

theorem leastNext (I : Interface) (c q i : X) :
    leastM I (S c) q i = cond (leastM I c q i) Z (cond (at3 (statusPR I) q i c) O Z) := by
  unfold leastM at3 leastPR
  rw [Equations.recS,chooseE,Equations.proj,Equations.zero,chooseE,threeModel]
  simp only [Equations.proj,Equations.zero,incE,Aperture.PRA.push,Fin.cases_zero]
  rfl

theorem leastAfter (I : Interface) (c q i : X)
    (hs : at3 (statusPR I) q i c ≠ Z) :
    leastM I (S c) q i = Z := by
  rw [leastNext,condNZ hs]
  by_cases h : leastM I c q i = Z
  · rw [h,condZ]
  · rw [condNZ h]

theorem leastMonotoneZero (I : Interface) (c d q i : X)
    (h : leastM I c q i = Z) (hd : c ≤ₚ d) :
    leastM I d q i = Z := by
  refine Model.induction (fun d => c ≤ₚ d → leastM I d q i = Z)
    (by unfold LEq leastM; pra_matrix) ?_ ?_ d hd
  · intro hz
    have e : c = Z := by simpa [LEq,subZ] using hz
    rwa [e] at h
  · intro j ih hj
    rcases ltOrEq hj with hlt|he
    · have hz := ih (lePred hlt)
      rw [leastNext,hz,condZ]
    · rwa [he] at h

theorem receiptAccepted (I : Interface) (k r : X) (h : receiptEval I k r ≠ Z) :
    leastM I (G r) (P k) (F r) ≠ Z ∧ at3 (statusPR I) (P k) (F r) (G r) ≠ Z := by
  have he : receiptEval I k r = cond (leastM I (G r) (P k) (F r)) Z (at3 (statusPR I) (P k) (F r) (G r)) := by
    unfold receiptEval at3 acceptedStatusPR leastM
    rw [chooseE,threeModel]
    simp only [Equations.proj,Equations.zero,Aperture.PRA.push]
    rfl
  rw [he] at h
  by_cases hz : leastM I (G r) (P k) (F r) = Z
  · rw [hz,condZ] at h
    exact False.elim (h rfl)
  · rw [condNZ hz] at h
    exact ⟨hz,h⟩

theorem receiptUnique (I : Interface) (k r s : X)
    (he : F r = F s) (hr : receiptEval I k r ≠ Z) (hs : receiptEval I k s ≠ Z) :
    r = s := by
  obtain ⟨hr1,hr2⟩ := receiptAccepted I k r hr
  obtain ⟨hs1,hs2⟩ := receiptAccepted I k s hs
  have e : G r = G s := by
    rcases Exec.leOrLt (G r) (G s) with h|h
    · rcases ltOrEq h with hlt|he'
      · exfalso
        apply hs1
        rw [← he]
        exact leastMonotoneZero I (S (G r)) (G s) (P k) (F r) (leastAfter I _ _ _ hr2) hlt
      · exact he'
    · exfalso
      apply hr1
      rw [he]
      exact leastMonotoneZero I (S (G s)) (G r) (P k) (F s) (leastAfter I _ _ _ hs2) h
  rw [← Specialize.decode r,← Specialize.decode s,he,e]

/-- A shared index prefix of two successful scans is a literal shared
receipt prefix. The result uses only finite numerical checker facts,
including its actual least-receipt selection. -/
theorem receiptPrefixUnique (I : Interface) (w v q j : X)
    (hw : ck I w q ≠ Z) (hv : ck I v q ≠ Z)
    (jw : j ≤ₚ width w) (jv : j ≤ₚ width v)
    (hidx : ∀ i, i <ₚ j → F (slot i w) = F (slot i v)) :
    ckAt I j w q = ckAt I j v q ∧
      (∀ i, i <ₚ j → slot i w = slot i v) := by
  have eq : ∀ i : X, i ≤ₚ j → ckAt I i w q = ckAt I i v q := by
    intro i
    refine Model.induction (fun i => i ≤ₚ j → ckAt I i w q = ckAt I i v q)
      (by unfold LEq ckAt ckRun; pra_matrix) ?_ ?_ i
    · intro _; simp [ckAt,ckRun,runZ,sndPair]
    · intro i ih hi
      have wi := leTrans hi jw
      have vi := leTrans hi jv
      have h1 := ckPrefixStep I w q i wi hw
      have h2 := ckPrefixStep I v q i vi hv
      have hp := ih (leTrans (leStep _) hi)
      have a := ckPrefixLive I w q (S i) wi hw
      have b := ckPrefixLive I v q (S i) vi hv
      rw [h1] at a
      rw [h2,← hp] at b
      have hslot := receiptUnique I (ckAt I i w q) _ _ (hidx i hi) a b
      rw [h1,h2,hp,hslot]
  refine ⟨eq j (leR _),?_⟩
  intro i hi
  have wi := leTrans hi jw
  have vi := leTrans hi jv
  have h1 := ckPrefixStep I w q i wi hw
  have h2 := ckPrefixStep I v q i vi hv
  have hp := eq i (leTrans (leStep _) hi)
  have a := ckPrefixLive I w q (S i) wi hw
  have b := ckPrefixLive I v q (S i) vi hv
  rw [h1] at a
  rw [h2,← hp] at b
  exact receiptUnique I (ckAt I i w q) _ _ (hidx i hi) a b

#print axioms receiptUnique
#print axioms receiptPrefixUnique
end Aperture.MarkerAddress.Model
