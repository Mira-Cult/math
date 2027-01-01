import OrdinalAnalysisAdaptersPAClockReflection436.MacroProperStable
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceMacroCap
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceMacroMeta
import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
namespace PALogic.Spec.PA.Signed.Preproof.FullSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix PALogic.Spec.PA.Signed.NormalizedMacro
open PALogic.Spec.PA.Signed.MacroPrefix.RawFamily
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
noncomputable def macroEqualChild (m:SourceMacro)(s i d:M):M:=
  let c:=canonicalReply m.rawFamily s i
  SmallPadding.padM (macroRawChild m s c d) Z (commonTail m.rawFamily s c) Z (childTail m.rawFamily s c)
def macroSelectedReceipt (m:SourceMacro)(s i:M):M:=NormalizedMacro.receiptM m.rawFamily s (canonicalReply m.rawFamily s i)
/-- Complete local logical contract for the actual five normalized source
macros, with only unary reply components canonicalized. -/
theorem macroLocalPoint (grow:PR 1)(gg:GrowLaw (M:=M) grow)(m:SourceMacro)(s i d:M)(h:Valid m.rawFamily s):
    localPoint leafCheckPR leafCapPR grow (macroNodeM (macroIndex m) m s d) i
      (resultM (selectedRule m s i) (macroEqualChild m s i d) (macroSelectedReceipt m s i))
      (resultM (selectedRule m s Z) (macroEqualChild m s Z d) (macroSelectedReceipt m s Z)):=by
  let f:=m.rawFamily
  let q:=macroNodeM (macroIndex m) m s d
  let r:=selectedRule m s i
  let c:=canonicalReply f s i
  let n:=macroEqualChild m s i d
  have fields:=macroFields m s d
  have endq:Preproof.endM q=NormalizedMacro.endM f s:=fields.2.1
  have ordq:ordM q=rankM f s:=fields.2.2.1
  have cap:=macroChildProper m s c d (receiptBoundAt leafCapPR grow q i r) h
  change properCore leafCheckPR n∧ordM n=equalRank f s c∧Preproof.endM n=nextEnd f s c∧_ at cap
  apply (pointView _ _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨selectedShape m s i q h endq,selectedStable m s i Z h,selectedResource _ m s i q h endq,?_⟩
  intro _
  have ca:=macroChildMeta m s c d h
  change cutM n=Z∧accM n=Z at ca
  refine ⟨cap.1,?_,?_,?_,?_,?_,?_⟩
  · rw [ca.1];exact leZ _
  · rw [ca.2];exact leZ _
  · rw [cap.2.2.1,endq]
    have loc:=(NormalizedMacro.stepLocal f m.law s c h).2
    change (if rtag r=lit 3 then pairIntro (rbranch r) (RawFamily.absent (rwitness r)) (NormalizedMacro.endM f s) (nextEnd f s c) else unaryIntro (rbranch r) (NormalizedMacro.endM f s) (nextEnd f s c)) at loc
    by_cases t:rtag r=lit 3
    · rw [ite_eq_left t] at loc
      apply (extrasUniversal _ _ _ t).mpr
      intro a ha
      obtain e|e|e:=by simpa only [memberCons] using loc a ha
      · exact (memberCons _ _ _).mpr (.inr ((memberCons _ _ _).mpr (.inl e)))
      · exact (memberCons _ _ _).mpr (.inl e)
      · exact (memberCons _ _ _).mpr (.inr ((memberCons _ _ _).mpr (.inr e)))
    · rw [ite_eq_right t] at loc
      have n7:rtag r≠lit 7:=by
        change NormalizedMacro.tagM f s c≠lit 7
        rcases normalizedTags m s c h with z|z|z|z|z <;> rw [z] <;> first | exact litNe 1 7 (by decide) | exact litNe 2 7 (by decide) | exact litNe 3 7 (by decide) | exact litNe 4 7 (by decide) | exact litNe 5 7 (by decide)
      exact (extrasOrdinary _ _ _ n7 t).mpr loc
  · rw [ordq]
    change ReceiptInfo (NormalizedMacro.receiptM f s c) (rankM f s) (debt r n) _
    by_cases t:rtag r=lit 4
    · rw [debtExist _ _ t];change NormalizedMacro.tagM f s c=lit 4 at t
      have p:=cap.2.2.2;rw [ite_eq_left t] at p;exact p
    · rw [debtOrdinary _ _ t];change NormalizedMacro.tagM f s c≠lit 4 at t
      have p:=cap.2.2.2;rw [ite_eq_right t] at p;exact p
  · apply leTrans (macroPaddedCap m s c d (capMax leafCapPR q i) h (capMaxLeft _ _ _) (leTrans (canonicalReplyBound f s i) (capMaxRight _ _ _))) (capAfterFloor _ _ gg _ _ _)
  · intro u
    have next0:=macroChildProper m s (canonicalReply f s Z) d Z h
    rw [cap.2.1]
    change equalRank f s c=ordM (macroEqualChild m s Z d)
    rw [show ordM (macroEqualChild m s Z d)=equalRank f s (canonicalReply f s Z) from next0.2.1]
    exact selectedRankStable m s i Z h u
#print axioms macroLocalPoint
end PALogic.Spec.PA.Signed.Preproof.FullSource
