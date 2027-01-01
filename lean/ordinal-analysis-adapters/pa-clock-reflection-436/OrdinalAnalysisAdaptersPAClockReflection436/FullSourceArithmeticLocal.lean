import OrdinalAnalysisAdaptersPAClockReflection436.ArithmeticProperLocalRule
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceCapRead
import OrdinalAnalysisAdaptersPAClockReflection436.SourcePaddingCap
import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Preproof.FullSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem ne (n m:Nat)(h:n≠m):(lit n:M)≠lit m:=fun e=>h (litInjective _ _ e)

theorem arithFields (s d:M):
    let p:=arithNodeM s d
    at1 tag p=lit 7∧endM p=Arithmetic.arithSeq s∧ordM p=at1 Arithmetic.Proper.rankPR s∧cutM p=Z∧accM p=Z:=by
  dsimp only;rw [arithNodeExact]
  have f:=nodeFields (lit 7:M) (Arithmetic.arithSeq s) (at1 Arithmetic.Proper.rankPR s) Z Z (pairN (lit 10) s) d Z Z
  exact ⟨f.1,f.2.1,f.2.2.1,f.2.2.2.1,f.2.2.2.2.1⟩

theorem arithCoreCapBound (s d N:M):coreCap leafCapPR (arithNodeM s d)≤ₚN↔
    MacroPrefix.crossBudget d≤ₚN∧crossBudget d≤ₚN∧at1 Arithmetic.Proper.capPR s≤ₚN:=by
  rw [sourceCoreCapBound _ _ _ (arithFields s d).1,(arithFields s d).2.1,arithLeafCap,normMaxLe,normMaxLe,Arithmetic.Proper.capExact]
  tauto

noncomputable def arithEqualChild (s i d:M):M:=
  let c:=arithNodeM (Arithmetic.Proper.nextPayload s i) d
  if F (Arithmetic.arithRule s i)=O then SmallPadding.padM c Z (at1 Arithmetic.Proper.commonTailPR s) Z (at2 Arithmetic.Proper.childTailPR s i) else c

theorem arithChildRead {k:Nat}(s i d:PR k)(v:Fin k→M):
    eval (arithChild s i d) v=arithEqualChild (eval s v) (eval i v) (eval d v):=by
  unfold arithChild arithEqualChild
  simp only [eqIfE',constE,oneE,fE,twoE,arithNodeRead,SmallPadding.padRead]
  rw [Arithmetic.arithRuleRead,←arithNodeExact,Equations.zero]
  rfl

theorem arithEqualFields (s i d:M)(h:Arithmetic.Proper.Guard s)(live:F (Arithmetic.arithRule s i)≠Z):
    let c:=arithEqualChild s i d
    properCore leafCheckPR c∧endM c=Arithmetic.arithSeq (Arithmetic.Proper.nextPayload s i)∧ordM c=Arithmetic.Proper.equalRank s i∧cutM c=Z∧accM c=Z:=by
  dsimp only
  have raw:=arithProper (Arithmetic.Proper.nextPayload s i) d (Arithmetic.Proper.guardStep _ _ h live)
  have f:=arithFields (Arithmetic.Proper.nextPayload s i) d
  unfold arithEqualChild
  rw [Arithmetic.Proper.equalRankExact]
  by_cases tag:F (Arithmetic.arithRule s i)=O
  · rw [ite_eq_left tag,ite_eq_left tag]
    have eq:=Arithmetic.Proper.equalCoordinates _ _ h.1 live
    have pd:=SmallPadding.padProper leafCheckPR _ Z (at1 Arithmetic.Proper.commonTailPR s) Z (at2 Arithmetic.Proper.childTailPR s i) raw
      (f.2.2.1.trans eq.1) (.inr ⟨rfl,eq.2.1⟩) (fun e=>False.elim (notLT _ e))
    exact ⟨pd.1,pd.2.2.1.trans f.2.1,pd.2.1,pd.2.2.2.1.trans f.2.2.2.1,pd.2.2.2.2.trans f.2.2.2.2⟩
  · rw [ite_eq_right tag,ite_eq_right tag];exact ⟨raw,f.2.1,f.2.2.1,f.2.2.2.1,f.2.2.2.2⟩

theorem arithEqualCap (s i d:M)(h:Arithmetic.Proper.Guard s)(live:F (Arithmetic.arithRule s i)≠Z):
    coreCap leafCapPR (arithEqualChild s i d)≤ₚcoreCap leafCapPR (arithNodeM s d):=by
  have b:=(arithCoreCapBound _ _ _).mp (leR (coreCap leafCapPR (arithNodeM s d)))
  have raw:coreCap leafCapPR (arithNodeM (Arithmetic.Proper.nextPayload s i) d)≤ₚcoreCap leafCapPR (arithNodeM s d):=by
    apply (arithCoreCapBound _ _ _).mpr
    rw [Arithmetic.Proper.childCap _ _ h.1 live];exact b
  have f:=arithEqualFields s i d h live
  unfold arithEqualChild at f ⊢
  by_cases tag:F (Arithmetic.arithRule s i)=O
  · rw [ite_eq_left tag] at f ⊢;exact SmallPadding.padCap _ _ _ _ _ _ _ _ f.1 raw
  · rw [ite_eq_right tag];exact raw

theorem arithRankStable (s i j:M)(h:Arithmetic.Proper.Guard s)(live:F (Arithmetic.arithRule s i)≠Z):
    Arithmetic.Proper.equalRank s i=Arithmetic.Proper.equalRank s j:=by
  have rr:=Arithmetic.Proper.arithRuleStable s i j h.1
  by_cases tag:F (Arithmetic.arithRule s i)=O
  · exact Arithmetic.Proper.binaryRankEqual _ _ _ h.1 tag
  · have tagj:F (Arithmetic.arithRule s j)≠O:=rr ▸ tag
    have livej:F (Arithmetic.arithRule s j)≠Z:=rr ▸ live
    rw [Arithmetic.Proper.equalRankExact,Arithmetic.Proper.equalRankExact,ite_eq_right tag,ite_eq_right tagj]
    have e:Arithmetic.Proper.nextPayload s i=Arithmetic.Proper.nextPayload s j:=by
      rw [Arithmetic.Proper.nextPayloadExact,Arithmetic.Proper.nextPayloadExact,Arithmetic.Proper.selectedBranchExact _ _ live,Arithmetic.Proper.selectedBranchExact _ _ livej,←rr]
      by_cases t:F (Arithmetic.arithRule s i)=lit 2
      · rw [ite_eq_left t,ite_eq_left t]
      · rw [ite_eq_right t,ite_eq_right t,ite_eq_right tag,ite_eq_right tag]
    rw [e]

/-- Complete proper local contract for the actual arithmetic family,
including actual true terminal, all-choice equal sibling ranks,
selected proper branch, unchanged cap and original paid receipt. -/
theorem arithmeticLocalPoint (grow:PR 1)(gg:GrowLaw (M:=M) grow)(s i d:M)(h:Arithmetic.Proper.Guard s):
    localPoint leafCheckPR leafCapPR grow (arithNodeM s d) i
      (resultM (Arithmetic.Proper.ruleM s i) (arithEqualChild s i d) (Arithmetic.Proper.receipt s i))
      (resultM (Arithmetic.Proper.ruleM s Z) (arithEqualChild s Z d) (Arithmetic.Proper.receipt s Z)):=by
  let q:=arithNodeM s d
  let r:=Arithmetic.Proper.ruleM s i
  let n:=arithEqualChild s i d
  have f:=arithFields s d
  apply (pointView _ _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨Arithmetic.Proper.actualRuleShape s i q h f.2.1,Arithmetic.Proper.actualStableRule s i Z h,Arithmetic.Proper.actualResourceRule _ s i q h,?_⟩
  intro nz
  have t:rtag r=F (Arithmetic.arithRule s i):=Arithmetic.Proper.ruleTag _ _
  have live:F (Arithmetic.arithRule s i)≠Z:=t ▸ nz
  have ts:=Arithmetic.Proper.liveTags s i h.1 live
  have n4:rtag r≠lit 4:=by rw [t];rcases ts with z|z|z <;> rw [z] <;> first | exact ne 1 4 (by decide) | exact ne 2 4 (by decide) | exact ne 5 4 (by decide)
  have n3:rtag r≠lit 3:=by rw [t];rcases ts with z|z|z <;> rw [z] <;> first | exact ne 1 3 (by decide) | exact ne 2 3 (by decide) | exact ne 5 3 (by decide)
  have n7:rtag r≠lit 7:=by rw [t];rcases ts with z|z|z <;> rw [z] <;> first | exact ne 1 7 (by decide) | exact ne 2 7 (by decide) | exact ne 5 7 (by decide)
  have ch:=arithEqualFields s i d h live
  refine ⟨ch.1,?_,?_,?_,?_,?_,?_⟩
  · rw [ch.2.2.2.1,f.2.2.2.1];exact leR _
  · rw [ch.2.2.2.2,f.2.2.2.2];exact leR _
  · apply (extrasOrdinary _ _ _ n7 n3).mpr
    rw [ch.2.1,f.2.1]
    exact (Arithmetic.Proper.stepLocal s i h.1).2
  · rw [debtOrdinary _ _ n4,ch.2.2.1,f.2.2.1]
    exact Arithmetic.Proper.stepReceipt _ _ _ h.1 live
  · exact leTrans (arithEqualCap _ _ _ h live) (leTrans (capMaxLeft _ _ _) (capAfterFloor _ _ gg _ _ _))
  · intro _
    have live0:F (Arithmetic.arithRule s Z)≠Z:=(Arithmetic.Proper.arithRuleStable s i Z h.1) ▸ live
    rw [ch.2.2.1,(arithEqualFields s Z d h live0).2.2.1]
    exact arithRankStable _ _ _ h live

/-- Actual source-frame arithmetic access step with the same sequent,
paid cross-omega descent and unchanged embedded numerical cap. -/
theorem arithmeticEntryLocalPoint (grow:PR 1)(gg:GrowLaw (M:=M) grow)(s i d:M)
    (h:UnifiedSource.Guard0 s d)(tag:F (G (MP.proofM s))=lit 8∨F (G (MP.proofM s))=lit 10∨F (G (MP.proofM s))=lit 11∨F (G (MP.proofM s))=lit 12∨F (G (MP.proofM s))=lit 13∨F (G (MP.proofM s))=lit 14∨F (G (MP.proofM s))=lit 15∨F (G (MP.proofM s))=lit 16∨F (G (MP.proofM s))=lit 17):
    let q:=UnifiedSource.leafM Z s d
    let r:M:=ruleViewM (lit 7) Z Z Z
    let n:=arithNodeM (Arithmetic.Proper.frameEntry s) d
    let p:=Arithmetic.Proper.entryReceipt s
    localPoint leafCheckPR leafCapPR grow q i (resultM r n p) (resultM r n p):=by
  dsimp only
  let q:=UnifiedSource.leafM Z s d
  let r:M:=ruleViewM (lit 7) Z Z Z
  let n:=arithNodeM (Arithmetic.Proper.frameEntry s) d
  have t:rtag r=lit 7:=(ruleViewFields (lit 7:M) Z Z Z).1
  have f:=UnifiedSource.fields (Z:M) s d
  have endq:endM q=GroundedMP.frameEnd s:=by rw [f.2.1,UnifiedSource.endOf,ite_eq_left rfl]
  have ordq:ordM q=at1 SourceLeaf.frameRankPR s:=by rw [f.2.2.1,UnifiedSource.ordOf,ite_eq_left rfl]
  have e:=arithFields (Arithmetic.Proper.frameEntry s) d
  have pcap:coreCap leafCapPR q≤ₚcoreCap leafCapPR q:=leR _
  have pb:=(oldCoreCapBound (Z:M) s d _ (fun m=>by cases m <;> exact fun e=>Equations.nz _ e.symm)
    (show (Z:M)≠lit 10 from fun e=>Equations.nz _ e.symm)).mp pcap
  have childcap:coreCap leafCapPR n≤ₚcoreCap leafCapPR q:=by
    apply (arithCoreCapBound _ _ _).mpr
    rw [Arithmetic.Proper.frameEntryCap]
    exact ⟨pb.1,pb.2.1,by rw [UnifiedSource.endOf,ite_eq_left rfl] at pb;exact pb.2.2.1⟩
  apply (pointView _ _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨tagAccessShape _ _ _ t,stableRefl _,?_,?_⟩
  · unfold resourceRule;rw [t];exact ⟨fun z=>False.elim (ne 7 4 (by decide) z),fun z=>False.elim (ne 7 6 (by decide) z)⟩
  · intro _
    refine ⟨arithProper _ _ (Arithmetic.Proper.frameEntryGuard s h.1 tag),?_,?_,?_,?_,?_,fun _=>rfl⟩
    · rw [e.2.2.2.1];exact leZ _
    · rw [e.2.2.2.2];exact leZ _
    · apply (extrasAccess _ _ _ t).mpr
      rw [e.2.1,Arithmetic.Proper.frameEntryEnd,endq];exact fun _ h=>h
    · rw [debtOrdinary _ _ (by rw [t];exact ne 7 4 (by decide)),e.2.2.1,ordq]
      exact Arithmetic.Proper.frameEntryPaid _ _ _ h.1 h.2.1 (leTrans pb.1 (leTrans (baseBelowReceipt _ _ _) (receiptBoundAtLeft _ _ _ _ _)))
    · exact leTrans childcap (leTrans (capMaxLeft _ _ _) (capAfterFloor _ _ gg _ _ _))

#print axioms arithChildRead
#print axioms arithmeticLocalPoint
#print axioms arithmeticEntryLocalPoint
end PALogic.Spec.PA.Signed.Preproof.FullSource
