import OrdinalAnalysisAdaptersPAClockReflection436.CompleteSourceDispatch
import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalSheet
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.CompleteSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

def ops : CoreLeafOps := ⟨rulePR,predPR,receiptPR⟩
def Point (grow:PR 1)(p i:M):Prop:=
  localPoint leafCheckPR leafCapPR grow p i
    (resultM (at2 rulePR p i) (at2 predPR p i) (at2 receiptPR p i))
    (resultM (at2 rulePR p Z) (at2 predPR p Z) (at2 receiptPR p Z))

/-- Actual selected source data remains the same on the older
non-paired, nonmacro, nonidentity rows. The proof transports exactly
the old local certificate under literal core-cap equality. -/
theorem oldPointSelected (grow:PR 1)(p i:M)(hp:properCore FullSource.leafCheckPR p)
    (no11:SourceLeaf.familyM p≠lit 11)(no12:SourceLeaf.familyM p≠lit 12)
    (notMacro:∀ m:SourceMacro,SourceLeaf.familyM p≠lit (FullSource.macroIndex m))
    (no2:SourceLeaf.familyM p≠lit 2)
    (frame:SourceLeaf.familyM p=Z→ F (G (MP.proofM (SourceLeaf.stateM p)))≠lit 7∧F (G (MP.proofM (SourceLeaf.stateM p)))≠lit 9)
    (h:localPoint FullSource.leafCheckPR FullSource.leafCapPR grow p i
      (resultM (at2 FullSource.rulePR p i) (at2 FullSource.predPR p i) (at2 FullSource.receiptPR p i))
      (resultM (at2 FullSource.rulePR p Z) (at2 FullSource.predPR p Z) (at2 FullSource.receiptPR p Z))):Point grow p i:=by
  unfold Point
  have ri:=oldResult p i no11 no12 notMacro no2 frame
  have rz:=oldResult p Z no11 no12 notMacro no2 frame
  rw [ri.1,ri.2.1,ri.2.2,rz.1,rz.2.1,rz.2.2]
  exact oldPoint grow p i _ _ hp h

theorem oldSourcePoint (grow:PR 1)(t s d i:M)(h:UnifiedSource.Guard t s d)
    (ht:t=Z∨t=O∨t=lit 3∨t=lit 4)
    (frame:t=Z→F (G (MP.proofM s))≠lit 7∧F (G (MP.proofM s))≠lit 9)
    (hpLocal:localPoint FullSource.leafCheckPR FullSource.leafCapPR grow (UnifiedSource.leafM t s d) i
      (resultM (at2 FullSource.rulePR (UnifiedSource.leafM t s d) i) (at2 FullSource.predPR (UnifiedSource.leafM t s d) i) (at2 FullSource.receiptPR (UnifiedSource.leafM t s d) i))
      (resultM (at2 FullSource.rulePR (UnifiedSource.leafM t s d) Z) (at2 FullSource.predPR (UnifiedSource.leafM t s d) Z) (at2 FullSource.receiptPR (UnifiedSource.leafM t s d) Z))):
    Point grow (UnifiedSource.leafM t s d) i:=by
  have hp:=FullSource.oldCore _ (UnifiedSource.leafProper t s d h)
  have f:=UnifiedSource.fields t s d
  apply oldPointSelected grow _ _ hp
  · rw [f.2.2.2.2.2.1]
    rcases ht with t|t|t|t <;> rw [t] <;> first | exact nL 0 11 (by decide) | exact nL 1 11 (by decide) | exact nL 3 11 (by decide) | exact nL 4 11 (by decide)
  · rw [f.2.2.2.2.2.1]
    rcases ht with t|t|t|t <;> rw [t] <;> first | exact nL 0 12 (by decide) | exact nL 1 12 (by decide) | exact nL 3 12 (by decide) | exact nL 4 12 (by decide)
  · rw [f.2.2.2.2.2.1]
    intro m
    rcases ht with t|t|t|t
    · rw [t];cases m <;> exact nL (M:=M) 0 _ (by decide)
    · rw [t];cases m <;> exact nL (M:=M) 1 _ (by decide)
    · rw [t];cases m <;> exact nL (M:=M) 3 _ (by decide)
    · rw [t];cases m <;> exact nL (M:=M) 4 _ (by decide)
  · rw [f.2.2.2.2.2.1]
    rcases ht with t|t|t|t <;> rw [t] <;> first | exact nL 0 2 (by decide) | exact nL 1 2 (by decide) | exact nL 3 2 (by decide) | exact nL 4 2 (by decide)
  · rw [f.2.2.2.2.2.1,f.2.2.2.2.2.2.1];exact frame
  · exact hpLocal

#print axioms oldSourcePoint
end PALogic.Spec.PA.Signed.Preproof.CompleteSource
