import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceMacroCap
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceBaseDispatch
import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
namespace PALogic.Spec.PA.Signed.Preproof.FullSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem ne (n m:Nat)(h:n≠m):(lit n:M)≠lit m:=fun e=>h (litInjective _ _ e)
def entryValue (m:SourceMacro)(s:M):M:=m.entryM (MP.formM s) (MP.envM s) (GroundedMP.frameEnd s)
theorem entryValueRead {k:Nat}(m:SourceMacro)(s:PR k)(v:Fin k→M):eval (entryState m s) v=entryValue m (eval s v):=by
  unfold entryState entryValue SourceMacro.entryM at3
  simp only [Aperture.PRA.Packed.Parametric.threeEActual,oneE]
  rfl

theorem entryReceiptRead {k:Nat}(m:SourceMacro)(s:PR k)(v:Fin k→M):
    eval (entryReceipt m s) v=SmallRank.receipt (S (MP.twice (F (MP.proofM (eval s v))))) Z Z (NormalizedMacro.tailM m.rawFamily (entryValue m (eval s v))) :=by
  unfold entryReceipt
  rw [NormalizedIdentity.at4ExprExact,incE,oneE,Equations.zero,oneE,entryValueRead]
  have e:at1 MP.twiceHeightPR (eval s v)=MP.twice (F (MP.proofM (eval s v))):=by
    unfold MP.twiceHeightPR MP.twice at1
    simp only [addE,oneE,fE]
    rfl
  rw [e];rfl

theorem entryMember (s:M):member (rawPos (ground (G (MP.formM s)) (MP.envM s))) (GroundedMP.frameEnd s):=by rw [GroundedMP.frameEndExact];exact memberHead _ _
theorem entryGuard (m:SourceMacro)(s:M)(h:VProof (MP.proofM s) (MP.formM s))(tag:F (G (MP.proofM s))=lit m.sourceTag):
    NormalizedMacro.Valid m.rawFamily (entryValue m s)∧NormalizedMacro.endM m.rawFamily (entryValue m s)=GroundedMP.frameEnd s:=
  m.entryValid _ _ _ _ h tag (entryMember s)

theorem entryPaid (m:SourceMacro)(s D k:M)(h:VProof (MP.proofM s) (MP.formM s))(tag:F (G (MP.proofM s))=lit m.sourceTag)
    (hd:G (MP.proofM s)≤ₚD)(bound:MacroPrefix.crossBudget D≤ₚk):
    ReceiptInfo (at1 (entryReceipt m (.proj 0)) s) (at1 SourceLeaf.frameRankPR s)
      (appendM (NormalizedMacro.rankM m.rawFamily (entryValue m s)) (consN Z Z)) k:=by
  have er:at1 (entryReceipt m (.proj 0)) s=SmallRank.receipt (S (MP.twice (F (MP.proofM s)))) Z Z (NormalizedMacro.tailM m.rawFamily (entryValue m s)):=by
    unfold at1;rw [entryReceiptRead,Equations.proj];rfl
  rw [er,SourceLeaf.frameRankExact,scaledRankExact,NormalizedMacro.rankExact,rankFiniteSucc]
  have z:triple (Z:M)=Z:=by unfold triple;rw [addZ,addZ]
  rw [z]
  have b:=m.entryBudget _ _ _ _ D h tag (entryMember s) hd
  exact receiptInfo _ _ _ _ _ (.inl (leSucc (leZ _))) (fun _=>leTrans (leStep _) (leTrans b bound))

/-- Paid, same-end access from an actual original source proof frame
into the selected original finite logical macro. -/
theorem macroEntryLocalPoint (grow:PR 1)(gg:GrowLaw (M:=M) grow)(m:SourceMacro)(s i d:M)
    (h:UnifiedSource.Guard0 s d)(tag:F (G (MP.proofM s))=lit m.sourceTag):
    let q:=UnifiedSource.leafM Z s d
    let r:M:=ruleViewM (lit 7) Z Z Z
    let n:=macroNodeM (macroIndex m) m (entryValue m s) d
    let p:=at1 (entryReceipt m (.proj 0)) s
    localPoint leafCheckPR leafCapPR grow q i (resultM r n p) (resultM r n p):=by
  dsimp only
  let q:=UnifiedSource.leafM Z s d
  let r:M:=ruleViewM (lit 7) Z Z Z
  let n:=macroNodeM (macroIndex m) m (entryValue m s) d
  have t:rtag r=lit 7:=(ruleViewFields (lit 7:M) Z Z Z).1
  have f:=UnifiedSource.fields (Z:M) s d
  have endq:Preproof.endM q=GroundedMP.frameEnd s:=by rw [f.2.1,UnifiedSource.endOf,ite_eq_left rfl]
  have ordq:ordM q=at1 SourceLeaf.frameRankPR s:=by rw [f.2.2.1,UnifiedSource.ordOf,ite_eq_left rfl]
  have e:=macroFields m (entryValue m s) d
  have hv:=entryGuard m s h.1 tag
  have pcap:coreCap leafCapPR q≤ₚcoreCap leafCapPR q:=leR _
  have pb:=(oldCoreCapBound (Z:M) s d _ (fun m=>by cases m <;> exact fun e=>Equations.nz _ e.symm)
    (show (Z:M)≠lit 10 from fun e=>Equations.nz _ e.symm)).mp pcap
  have childcap:coreCap leafCapPR n≤ₚcoreCap leafCapPR q:=by
    apply (macroCoreCapBound _ _ _ _).mpr
    rw [show NormalizedMacro.cap m.rawFamily (entryValue m s)=resourceBound (GroundedMP.frameEnd s) from NormalizedMacro.entryCap m _ _ _ _ h.1 tag (entryMember s)]
    exact ⟨pb.1,pb.2.1,by rw [UnifiedSource.endOf,ite_eq_left rfl] at pb;exact pb.2.2.1⟩
  apply (pointView _ _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨tagAccessShape _ _ _ t,stableRefl _,?_,?_⟩
  · unfold resourceRule;rw [t];exact ⟨fun z=>False.elim (ne 7 4 (by decide) z),fun z=>False.elim (ne 7 6 (by decide) z)⟩
  · intro _
    refine ⟨macroProper _ _ _ hv.1,?_,?_,?_,?_,?_,fun _=>rfl⟩
    · rw [e.2.2.2.1];exact leZ _
    · rw [e.2.2.2.2];exact leZ _
    · apply (extrasAccess _ _ _ t).mpr
      rw [e.2.1,hv.2,endq];exact fun _ h=>h
    · rw [debtOrdinary _ _ (by rw [t];exact ne 7 4 (by decide)),e.2.2.1,ordq]
      exact entryPaid _ _ _ _ h.1 tag h.2.1 (leTrans pb.1 (leTrans (baseBelowReceipt _ _ _) (receiptBoundAtLeft _ _ _ _ _)))
    · exact leTrans childcap (leTrans (capMaxLeft _ _ _) (capAfterFloor _ _ gg _ _ _))
theorem sourceChoiceRead {k:Nat}(m:SourceMacro)(t:PR k)(f:Nat→SourceMacro→PR k)(z:PR k)(v:Fin k→M)
    (h:eval t v=lit m.sourceTag):eval (sourceChoice t f z) v=eval (f (macroIndex m) m) v:=by
  unfold sourceChoice
  rw [UnifiedSource.switchRead,h]
  cases m <;> simp [macros,macroIndex,SourceMacro.sourceTag,List.find?,ne]

theorem macroFrameResult (m:SourceMacro)(s i d:M)(tg:F (G (MP.proofM s))=lit m.sourceTag):
    let p:=UnifiedSource.leafM Z s d
    at2 rulePR p i=ruleViewM (lit 7) Z Z Z∧
    at2 predPR p i=macroNodeM (macroIndex m) m (entryValue m s) d∧
    at2 receiptPR p i=at1 (entryReceipt m (.proj 0)) s:=by
  dsimp only
  let p:=UnifiedSource.leafM Z s d
  obtain ⟨_,_,_,_,_,ht,hs,hd⟩:=UnifiedSource.fields Z s d
  have eqS:eval (one SourceLeaf.stateP (.proj 0)) (push p (push i Fin.elim0))=s:=by rw [oneE,Equations.proj];exact hs
  have eqD:eval (one auxP (.proj 0)) (push p (push i Fin.elim0))=d:=by rw [oneE,Equations.proj];exact hd
  have eqT:eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))=Z:=by rw [oneE,Equations.proj];exact ht
  have st:eval (SourceLeaf.sourceTag (one SourceLeaf.stateP (.proj 0))) (push p (push i Fin.elim0))=lit m.sourceTag:=by rw [sourceTagRead,eqS,tg]
  refine ⟨?_,?_,?_⟩
  · unfold rulePR at2
    rw [chooseE,eqT,condZ]
    unfold frameRule
    rw [sourceChoiceRead m _ _ _ _ st]
    unfold NormalizedIdentity.view ruleViewM
    simp only [pairE,constE,Equations.zero]
  · unfold predPR at2
    rw [chooseE,eqT,condZ]
    unfold framePred
    rw [sourceChoiceRead m _ _ _ _ st]
    unfold entryNode
    rw [macroNodeRead,entryValueRead,eqS,eqD,macroNodeExact]
  · unfold receiptPR at2
    rw [chooseE,eqT,condZ]
    unfold frameReceipt
    rw [sourceChoiceRead m _ _ _ _ st,entryReceiptRead,eqS]
    unfold at1
    rw [entryReceiptRead,Equations.proj]
    rfl
#print axioms macroFrameResult
#print axioms macroEntryLocalPoint
end PALogic.Spec.PA.Signed.Preproof.FullSource
