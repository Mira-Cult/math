import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceMPCapAssembly
import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.FullSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem mpRuleData (p i j d:M)(h:UnifiedSource.Guard1 p d):
    let r:=NormalizedMP.ruleM p i
    (rtag r=lit 6∨rtag r=O)∧stableRule r (NormalizedMP.ruleM p j)∧
    cutResourceIndex (rprincipal r)=Z∧
    GroundedMP.endM (GroundedMP.nextM p i)=consN (rbranch r) (GroundedMP.endM p):=by
  dsimp only
  have live:=h.2.1
  cases h.1.1 with
  | stage0 s hp tg=>
    rw [(NormalizedMP.cutView0 s i hp tg).1,(NormalizedMP.cutView0 s j hp tg).1,
      (NormalizedMP.cutView0 s i hp tg).2,mpEnd0]
    unfold NormalizedIdentity.viewM rtag rprincipal rbranch cutResourceIndex
    simp only [fstPair,sndPair,rawNeg,show (O:M)≠lit 2 from nL 1 2 (by decide),show (O:M)≠lit 3 from nL 1 3 (by decide),false_or,ite_false,true_or,true_and]
    unfold stableRule
    simp [NormalizedIdentity.viewM,rtag,rprincipal,rwitness,rbranch,fstPair,sndPair,nL 6 4 (by decide),nL 6 2 (by decide),nL 6 5 (by decide)]
  | stage1 s hp tg=>
    rw [(NormalizedMP.cutView1 s i).1,(NormalizedMP.cutView1 s j).1,(NormalizedMP.cutView1 s i).2,mpEnd1]
    unfold NormalizedIdentity.viewM rtag rprincipal rbranch cutResourceIndex
    simp only [fstPair,sndPair,rawNeg,show (O:M)≠lit 2 from nL 1 2 (by decide),show (O:M)≠lit 3 from nL 1 3 (by decide),false_or,ite_false,true_or,true_and]
    unfold stableRule
    simp [NormalizedIdentity.viewM,rtag,rprincipal,rwitness,rbranch,fstPair,sndPair,nL 6 4 (by decide),nL 6 2 (by decide),nL 6 5 (by decide)]
  | stage2 s hp tg=>
    rw [(NormalizedMP.conjunctionView s i).1,(NormalizedMP.conjunctionView s j).1,
      (NormalizedMP.conjunctionView s i).2.2.2,mpEnd2]
    unfold NormalizedIdentity.viewM rtag rprincipal rbranch cutResourceIndex
    simp only [fstPair,sndPair,rawNeg,show (O:M)≠lit 2 from nL 1 2 (by decide),show (O:M)≠lit 3 from nL 1 3 (by decide),false_or,ite_false,or_true,true_and]
    unfold stableRule
    simp [NormalizedIdentity.viewM,rtag,rprincipal,rwitness,rbranch,fstPair,sndPair,show (O:M)≠lit 4 from nL 1 4 (by decide),show (O:M)≠lit 2 from nL 1 2 (by decide),show (O:M)≠lit 5 from nL 1 5 (by decide)]
  | source s hp=>
    rw [show MP.modeM (pairN (lit 3) s)=lit 3 from fstPair _ _] at live
    exact False.elim (notLT _ live)
  | identity s hp=>
    rw [show MP.modeM (pairN (lit 4) s)=lit 4 from fstPair _ _] at live
    exact False.elim (notLT _ (leTrans live (leStep _)))

theorem mpPointRaw (grow:PR 1)(gg:GrowLaw (M:=M) grow)(p i d:M)(h:UnifiedSource.Guard1 p d):
    let q:=UnifiedSource.leafM O p d
    localPoint leafCheckPR leafCapPR grow q i
      (resultM (NormalizedMP.ruleM p i) (mpSelected p i d) (NormalizedMP.Equal.equalStep p d))
      (resultM (NormalizedMP.ruleM p Z) (mpSelected p Z d) (NormalizedMP.Equal.equalStep p d)):=by
  dsimp only
  let q:=UnifiedSource.leafM O p d
  let n:=mpSelected p i d
  let r:=NormalizedMP.ruleM p i
  have data:=mpRuleData p i Z d h
  dsimp only at data
  have t4:rtag r≠lit 4:=by
    unfold r;rcases data.1 with t|t
    · rw [t];exact nL 6 4 (by decide)
    · rw [t];exact nL 1 4 (by decide)
  have t7:rtag r≠lit 7:=by
    unfold r;rcases data.1 with t|t
    · rw [t];exact nL 6 7 (by decide)
    · rw [t];exact nL 1 7 (by decide)
  have t3:rtag r≠lit 3:=by
    unfold r;rcases data.1 with t|t
    · rw [t];exact nL 6 3 (by decide)
    · rw [t];exact nL 1 3 (by decide)
  have pb:crossBudget d≤ₚcoreCap leafCapPR q:=((oldCap1 p d _).mp (leR _)).2.1
  have pay:=leTrans pb (leTrans (baseBelowReceipt leafCapPR q i) (receiptBoundAtLeft leafCapPR grow q i r))
  have child:=UnifiedSource.mpChildProper p i d (receiptBoundAt leafCapPR grow q i r) h pay
  have child0:=UnifiedSource.mpChildProper p Z d (crossBudget d) h (leR _)
  change properCore UnifiedSource.leafCheckPR n∧_ at child
  change properCore UnifiedSource.leafCheckPR (mpSelected p Z d)∧_ at child0
  have md:=mpChildMeta p i d h
  rw [←mpSelectedExact] at md
  apply (pointView _ _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨mpShape p i d h,data.2.1,?_,?_⟩
  · unfold resourceRule
    exact ⟨fun e=>False.elim (t4 e),fun _=>by rw [data.2.2.1];exact leZ _⟩
  · intro _
    refine ⟨oldCore _ child.1,?_,?_,?_,?_,?_,?_⟩
    · rw [(mpLeafFields p d).2.2.1];exact md.1
    · rw [(mpLeafFields p d).2.2.2,md.2];exact leR _
    · unfold withExtras ruleExtras
      have ec:endM (mpSelected p i d)=GroundedMP.endM (GroundedMP.nextM p i):=child.2.2.1
      rw [ite_eq_right t7,ite_eq_right t3,(mpLeafFields p d).1,ec,data.2.2.2]
      intro a ha;rw [memberCons] at ha
      apply (memberAppend _ _ _).mpr
      rcases ha with e|e
      · exact .inl (e ▸ memberHead _ _)
      · exact .inr e
    · unfold debt;rw [ite_eq_right t4,(mpLeafFields p d).2.1];exact child.2.2.2
    · exact leTrans (mpSelectedCap p i d _ h (leR _)) (leTrans (capMaxLeft _ _ _) (capAfterFloor _ _ gg _ _ _))
    · intro _;exact child.2.1.trans child0.2.1.symm

theorem mpPoint (grow:PR 1)(gg:GrowLaw (M:=M) grow)(p i d:M)(h:UnifiedSource.Guard1 p d):
    let q:=UnifiedSource.leafM O p d
    localPoint leafCheckPR leafCapPR grow q i
      (resultM (at2 rulePR q i) (at2 predPR q i) (at2 receiptPR q i))
      (resultM (at2 rulePR q Z) (at2 predPR q Z) (at2 receiptPR q Z)):=by
  dsimp only
  have ri:=mpResult p i d
  have rz:=mpResult p Z d
  dsimp only at ri rz
  rw [ri.1,ri.2.1,ri.2.2,rz.1,rz.2.1,rz.2.2]
  exact mpPointRaw grow gg p i d h

theorem frameMPGuard (s d:M)(h:UnifiedSource.Guard0 s d)(tag:F (G (MP.proofM s))=Z):
    UnifiedSource.Guard1 (pairN Z s) d:=by
  refine ⟨⟨MP.Valid.stage0 s h.1 tag,.inr ?_⟩,?_,?_,?_⟩
  · rw [show MP.payloadM (pairN Z s)=s from sndPair _ _];exact h.2.1
  · rw [show MP.modeM (pairN Z s)=Z from fstPair _ _];exact leSucc (leZ _)
  · rw [mpEnd0];exact h.2.2.1
  · rw [mpEnd0];exact h.2.2.2

theorem frameMPCap (s d:M):
    coreCap leafCapPR (UnifiedSource.leafM Z s d)=coreCap leafCapPR (UnifiedSource.leafM O (pairN Z s) d):=by
  have l:coreCap leafCapPR (UnifiedSource.leafM Z s d)≤ₚcoreCap leafCapPR (UnifiedSource.leafM O (pairN Z s) d):=by
    apply (oldCap0 s d _).mpr
    have h:=(oldCap1 (pairN Z s) d _).mp (leR _)
    rw [mpEnd0,show MP.payloadM (pairN Z s)=s from sndPair _ _] at h;exact h
  have r:coreCap leafCapPR (UnifiedSource.leafM O (pairN Z s) d)≤ₚcoreCap leafCapPR (UnifiedSource.leafM Z s d):=by
    apply (oldCap1 (pairN Z s) d _).mpr
    rw [mpEnd0,show MP.payloadM (pairN Z s)=s from sndPair _ _]
    exact (oldCap0 s d _).mp (leR _)
  exact (ltOrEq l).resolve_left (fun lt=>notLT _ (leTrans lt r))

theorem frameMPPoint (grow:PR 1)(gg:GrowLaw (M:=M) grow)(s i d:M)
    (h:UnifiedSource.Guard0 s d)(tg:F (G (MP.proofM s))=Z):
    let q:=UnifiedSource.leafM Z s d
    localPoint leafCheckPR leafCapPR grow q i
      (resultM (at2 rulePR q i) (at2 predPR q i) (at2 receiptPR q i))
      (resultM (at2 rulePR q Z) (at2 predPR q Z) (at2 receiptPR q Z)):=by
  dsimp only
  have ri:=frameMPResult s i d tg
  have rz:=frameMPResult s Z d tg
  dsimp only at ri rz
  rw [ri.1,ri.2.1,ri.2.2,rz.1,rz.2.1,rz.2.2]
  let q:=UnifiedSource.leafM Z s d
  let q':=UnifiedSource.leafM O (pairN Z s) d
  let r:=NormalizedMP.ruleM (pairN Z s) i
  have old:=mpPointRaw grow gg (pairN Z s) i d (frameMPGuard s d h tg)
  dsimp only at old
  have oldv:=(pointView _ _ _ _ _ _ _ _ _ _ _).mp old
  have endEq:endM q=endM q':=by rw [UnifiedSource.frameEnd,(mpLeafFields _ _).1,mpEnd0]
  have ordEq:ordM q=ordM q':=by
    rw [(UnifiedSource.fields Z s d).2.2.1,(mpLeafFields _ _).2.1,NormalizedMP.rankExact,NormalizedMP.coeff0,
      (show NormalizedMP.count (pairN Z s)=Z from NormalizedMP.countSource Z s (nL 0 2 (by decide)) (nL 0 4 (by decide)))]
    unfold UnifiedSource.ordOf;rw [ite_eq_left rfl,SourceLeaf.frameRankExact]
  have cutEq:cutM q=cutM q':=by
    rw [(UnifiedSource.fields Z s d).2.2.2.1,(mpLeafFields _ _).2.2.1]
    unfold UnifiedSource.cutOf;rw [ite_eq_right (show (Z:M)≠lit 2 from nL 0 2 (by decide))]
  have accEq:accM q=accM q':=(UnifiedSource.fields Z s d).2.2.2.2.1.trans (mpLeafFields _ _).2.2.2.symm
  have capEq:=frameMPCap s d
  have tagNZ:rtag r≠Z:=by
    unfold r
    rw [(NormalizedMP.cutView0 s i h.1 tg).1]
    change rtag (ruleViewM (lit 6:M) _ _ _)≠Z
    rw [(ruleViewFields (lit 6:M) _ _ _).1]
    exact nL (M:=M) 6 0 (by decide)
  apply (pointView _ _ _ _ _ _ _ _ _ _ _).mpr
  -- The source frame and MP phase-zero are extensionally equal on all
  -- fields consumed by this actual selected local rule.
  refine ⟨ruleShapeTransport q' q i r oldv.1 (fun e=>False.elim (tagNZ e))
    (fun _ _ _ x=>endEq.symm ▸ x) (fun _ x=>cutEq.symm ▸ x),oldv.2.1,?_,?_⟩
  · exact resourceRuleMono leafCapPR q' q r oldv.2.2.1 (capEq.symm ▸ leR _)
  · intro live
    have c:=oldv.2.2.2 live
    rw [←endEq,←ordEq,←cutEq,←accEq] at c
    have rc:receiptBoundAt leafCapPR grow q i r=receiptBoundAt leafCapPR grow q' i r:=by unfold receiptBoundAt receiptBound capAfter capMax;rw [capEq]
    have ca:capAfter leafCapPR grow q i r=capAfter leafCapPR grow q' i r:=by unfold capAfter capMax;rw [capEq]
    rw [rc,ca];exact c

#print axioms frameMPPoint
#print axioms mpPoint
end PALogic.Spec.PA.Signed.Preproof.FullSource
