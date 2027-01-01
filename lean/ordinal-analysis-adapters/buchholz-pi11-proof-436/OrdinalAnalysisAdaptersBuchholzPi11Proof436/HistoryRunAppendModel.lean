import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryRunModel
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
namespace Aperture.PRA.ParameterFreeHistoryModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel
open ParameterFreeReaders.Numeric (runtimePR runScanStepPR legalPR)
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]

theorem alignStep (p : PR 3) (s t r : M) (he:G t=G s) (hf:F t=appendM (F s) r)
    (hs:G s=Z ∨ F s≠Z) :
    G (at1 (runScanStepPR p) t)=G (at1 (runScanStepPR p) s) ∧
    F (at1 (runScanStepPR p) t)=appendM (F (at1 (runScanStepPR p) s)) r := by
  have es:s=pairN (F s) (G s):=(decodePair s).symm
  have et:t=pairN (appendM (F s) r) (G s):=by rw [←hf,←he,decodePair]
  have hst : at1 (runScanStepPR p) s = at1 (runScanStepPR p) (pairN (F s) (G s)) := congrArg _ es
  have htt : at1 (runScanStepPR p) t = at1 (runScanStepPR p) (pairN (appendM (F s) r) (G s)) := congrArg _ et
  rw [hst,htt]
  by_cases hz:G s=Z
  · rw [runFrozen p _ _ (Or.inr hz),runFrozen p _ _ (Or.inr hz),fstPair,fstPair,sndPair,sndPair]
    exact ⟨rfl,rfl⟩
  · have hw:F s≠Z := hs.resolve_left hz
    have hc:=consDecode hw
    rw [←hc,appendConsM,runStep,runStep]
    simp [(show consN (head (F s)) (tail (F s))≠Z from Equations.nz _),
      (show consN (head (F s)) (appendM (tail (F s)) r)≠Z from Equations.nz _),hz,
      headCons,tailCons,fstPair,sndPair]

theorem runAlign (p : PR 3) (w r v i : M) (hi:i≤ₚ width w) :
    G (hrun p i (appendM w r) v)=G (hrun p i w v) ∧
    F (hrun p i (appendM w r) v)=appendM (F (hrun p i w v)) r := by
  revert hi
  refine Model.induction (fun i => i≤ₚ width w → G (hrun p i (appendM w r) v)=G (hrun p i w v) ∧
    F (hrun p i (appendM w r) v)=appendM (F (hrun p i w v)) r)
    (by unfold hrun appendM;pra_matrix) ?_ ?_ i
  · intro _; simp only [hrun,runZ,sndPair,fstPair,and_self]
  · intro i ih h
    obtain ⟨he,hf⟩:=ih (leTrans (leStep _) h)
    simp only [hrun,runS]
    change G (at1 (runScanStepPR p) (hrun p i (appendM w r) v))=G (at1 (runScanStepPR p) (hrun p i w v)) ∧ _
    apply alignStep _ _ _ _ he hf
    by_cases hz:G (hrun p i w v)=Z
    · exact Or.inl hz
    · right;rw [hrunWordIf _ _ _ _ hz]
      exact bounds.mp h

theorem runValueAppend (p : PR 3) (w r v : M) :
    runValue p (appendM w r) v=runValue p r (runValue p w v) := by
  rw [runValueWidth p (appendM w r) v,runValueWidth p r (runValue p w v)]
  -- unfold using the width law and the split run identity
  rw [runValueWidth p w v]
  let s:=hrun p (width w) w v
  let t:=hrun p (width w) (appendM w r) v
  obtain ⟨he,hf⟩:=runAlign p w r v (width w) (leR _)
  change G t=G s at he
  change F t=appendM (F s) r at hf
  have et:t=pairN (appendM (F s) r) (G s):=by rw [←hf,←he,decodePair]
  unfold hrun
  rw [appendWidthM,Aperture.PRA.Packed.runPlus]
  change G (Aperture.PRA.Packed.run (runScanStepPR p) (width r) t)=
    G (Aperture.PRA.Packed.run (runScanStepPR p) (width r) (pairN r (G s)))
  by_cases hz:G s=Z
  · rw [et,hz,runStable (runFrozen p _ _ (Or.inr rfl)),runStable (runFrozen p _ _ (Or.inr rfl)),sndPair,sndPair]
  · have hw:F s=Z := (hrunWordIf p w v _ hz).trans (widthEnd w)
    rw [et,hw,appendNilM]

#print axioms alignStep
#print axioms runAlign
#print axioms runValueAppend
end Aperture.PRA.ParameterFreeHistoryModel
