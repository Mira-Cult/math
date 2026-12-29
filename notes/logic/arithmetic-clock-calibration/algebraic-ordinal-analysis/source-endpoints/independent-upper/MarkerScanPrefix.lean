import NativeOneAskOrder
import MarkerCanonicalPrefix

namespace Aperture.MarkerAddress.Model
open Aperture.PRA Bridge Code
open Aperture.PRA.Rows
open NativeLongAsk.FinitePlan.Numeric (scanEmpty scanStop compareScan)
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

theorem scanMatch (r s u v : X) (h : F r = F s) :
    at1 scanStepPR (scanStateM (consN r u) (consN s v) Z) = scanStateM u v Z := by
  unfold at1 scanStepPR scanStateM
  simp only [pra_eval,Aperture.PRA.push,Fin.cases_zero,consN]
  simp only [ltIf,pra_eval,Aperture.PRA.push,Fin.cases_zero]
  change cond (F (head (consN s v)) ⊖ₚ F (head (consN r u)))
    (cond (F (head (consN r u)) ⊖ₚ F (head (consN s v)))
      (pairN (tail (consN r u)) (pairN (tail (consN s v)) Z)) _) _ = _
  rw [headCons,headCons,h,subSelf,condZ,condZ,tailCons,tailCons]

theorem scanGreater (r s u v : X) (h : F s <ₚ F r) :
    at1 scanStepPR (scanStateM (consN r u) (consN s v) Z) =
      scanStateM (consN r u) (consN s v) (S (S Z)) := by
  unfold at1 scanStepPR
  simp only [scanStateM,pra_eval,Aperture.PRA.push,Fin.cases_zero,consN]
  simp only [Exec.lessE,oneE,Equations.proj,pairE,incE,Equations.zero,fE,gE,headE,tailE,Aperture.PRA.push,Fin.cases_zero,fstPair,sndPair]
  rw [show S (pairN r u) = consN r u from rfl,show S (pairN s v) = consN s v from rfl,
      headCons,headCons]
  rw [Exec.large (leTrans (leStep _) h),Exec.small h]

/-- Every common index prefix is executed literally by the comparator,
with both residual words still at scanner status zero. -/
theorem scanSharedPrefix (a b j : X)
    (ja : j ≤ₚ width a) (jb : j ≤ₚ width b)
    (h : ∀ i, i <ₚ j → F (slot i a) = F (slot i b)) :
    run scanStepPR j (scanStateM a b Z) = scanStateM (drop j a) (drop j b) Z := by
  refine Model.induction (fun i => i ≤ₚ j →
    run scanStepPR i (scanStateM a b Z) = scanStateM (drop i a) (drop i b) Z)
    (by unfold LEq scanStateM drop; pra_matrix) ?_ ?_ j (leR _)
  · intro _; rw [runZ,dropZ,dropZ]
  · intro i ih hi
    have ua := leTrans hi ja
    have ub := leTrans hi jb
    rw [runS,ih (leTrans (leStep _) hi),splitDrop ua,splitDrop ub,scanMatch _ _ _ _ (h i hi)]

/-- For a comparison whose inputs share a given prefix, the smaller
word cannot terminate exactly at that prefix. -/
theorem smallerExtends (a b j : X)
    (ja : j ≤ₚ width a) (jb : j ≤ₚ width b)
    (hp : ∀ i, i <ₚ j → F (slot i a) = F (slot i b))
    (hc : at2 indexComparePR a b = O) :
    j <ₚ width a := by
  rcases ltOrEq ja with hl|he
  · exact hl
  exfalso
  have eq := scanSharedPrefix a b j ja jb hp
  have hz : drop j a = Z := by rw [he,widthEnd]
  rw [hz] at eq
  have step : run scanStepPR (S j) (scanStateM a b Z) =
    scanStateM Z (drop j b) (S (S Z)) := by
    rw [runS,eq,scanEmpty]
  have bound : S j ≤ₚ S a := leSucc (leTrans ja (widthBound _))
  have final := pad step (scanStop _ _ _ (Equations.nz _)) bound
  have e := (compareScan _ _).mp hc
  rw [final,scanStateM,sndPair,sndPair] at e
  exact Equations.nz _ (Equations.inj _ _ e)

/-- During a descending stream sharing a common prefix, the next
index (when already present on the larger word) cannot increase. -/
theorem smallerNextIndex (a b j : X)
    (ja : j <ₚ width a) (jb : j <ₚ width b)
    (hp : ∀ i, i <ₚ j → F (slot i a) = F (slot i b))
    (hc : at2 indexComparePR a b = O) :
    F (slot j a) ≤ₚ F (slot j b) := by
  rcases Exec.leOrLt (F (slot j a)) (F (slot j b)) with e|e
  · exact e
  exfalso
  have firstRun := scanSharedPrefix a b j (leTrans (leStep _) ja) (leTrans (leStep _) jb) hp
  have step : run scanStepPR (S j) (scanStateM a b Z) =
    scanStateM (drop j a) (drop j b) (S (S Z)) := by
    rw [runS,firstRun,splitDrop ja,splitDrop jb,scanGreater _ _ _ _ e]
  have bound : S j ≤ₚ S a := leSucc (leTrans (leTrans (leStep _) ja) (widthBound _))
  have final := pad step (scanStop _ _ _ (Equations.nz _)) bound
  have eq := (compareScan _ _).mp hc
  rw [final,scanStateM,sndPair,sndPair] at eq
  exact Equations.nz _ (Equations.inj _ _ eq)

#print axioms scanSharedPrefix
#print axioms smallerExtends
#print axioms smallerNextIndex
end Aperture.MarkerAddress.Model
