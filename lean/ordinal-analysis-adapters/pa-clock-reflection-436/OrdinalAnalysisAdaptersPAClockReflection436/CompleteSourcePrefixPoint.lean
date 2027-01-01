import OrdinalAnalysisAdaptersPAClockReflection436.CompleteSourcePairedDispatch
import OrdinalAnalysisAdaptersPAClockReflection436.SourcePaddingCap
import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalTransport
import OrdinalAnalysisAdaptersPAClockReflection436.PairedPrefixContract
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace PALogic.Spec.PA.Signed.Preproof.CompleteSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

private theorem prefixRawMeta (s i d:M)(h:PairedPrefix.Valid s d)(live:PairedPrefix.Live s i):
    let q:=prefixRaw s i d
    properCore leafCheckPR q ∧ ordM q=rank Z (PairedPrefix.childTail s i) ∧
      endM q=PairedPrefix.nextEnd s i ∧ cutM q=Z ∧ accM q=Z :=by
  dsimp only
  unfold prefixRaw
  rcases PairedPrefix.nextKindCases s i with kg|kg|kg
  · rw [ite_eq_left kg,PairedPrefix.childTailExact,ite_eq_left kg,PairedPrefix.nextEndExact,ite_eq_left kg]
    let n:=PairedPrefix.nextPayload s i
    have pn:=prefixProper n d (PairedPrefix.nextPrefixValid s i d h live kg)
    have f:=prefixFields n d
    exact ⟨pn,f.2.2.1.trans (PairedPrefix.rankExact n),f.2.1,f.2.2.2.1,f.2.2.2.2.1⟩
  · rw [ite_eq_right (by rw [kg];exact Equations.nz _),ite_eq_left kg,PairedPrefix.childTailExact,ite_eq_right (by rw [kg];exact Equations.nz _),ite_eq_left kg,PairedPrefix.nextEndExact,ite_eq_right (by rw [kg];exact Equations.nz _),ite_eq_left kg]
    let n:=PairedPrefix.nextPayload s i
    have pn:=pairedProper n d (PairedPrefix.nextPairValid s i d h kg)
    have f:=pairedFields n d
    exact ⟨pn,f.2.2.1.trans (PairedProper.rankExact n),f.2.1,f.2.2.2.1,f.2.2.2.2.1⟩
  · rw [ite_eq_right (by rw [kg];exact (show (lit 2:M)≠Z from nL 2 0 (by decide))),ite_eq_right (by rw [kg];exact (show (lit 2:M)≠O from nL 2 1 (by decide)))]
    exact PairedPrefix.resourceSuccessor leafCheckPR s i kg

private theorem prefixRawCap (s i d C:M)(h:PairedPrefix.Valid s d)(live:PairedPrefix.Live s i)
    (hc:coreCap leafCapPR (prefixNodeM s d)≤ₚC):coreCap leafCapPR (prefixRaw s i d)≤ₚC:=by
  have b:=(prefixCoreCapBound s d C).mp hc
  unfold prefixRaw
  rcases PairedPrefix.nextKindCases s i with kg|kg|kg
  · rw [ite_eq_left kg]
    exact (prefixCoreCapBound _ _ _).mpr ⟨b.1,b.2.1,PairedPrefix.nextPrefixCap s i d C h live b.2.2 kg⟩
  · rw [ite_eq_right (by rw [kg];exact Equations.nz _),ite_eq_left kg]
    exact (pairedCoreCapBound _ _ _).mpr ⟨b.1,b.2.1,PairedPrefix.nextPairCap s i d C h live b.2.2 kg⟩
  · rw [ite_eq_right (by rw [kg];exact (show (lit 2:M)≠Z from nL 2 0 (by decide))),ite_eq_right (by rw [kg];exact (show (lit 2:M)≠O from nL 2 1 (by decide)))]
    exact PairedPrefix.resourceCap leafCheckPR leafCapPR s i C b.2.2 kg

noncomputable def prefixSelected (s i d:M):M:=SmallPadding.padM (prefixRaw s i d) Z (PairedPrefix.targetTail s i) Z (PairedPrefix.childTail s i)

private theorem prefixSelectedMeta (s i d:M)(h:PairedPrefix.Valid s d)(live:PairedPrefix.Live s i):
    let n:=prefixSelected s i d
    properCore leafCheckPR n ∧ ordM n=rank Z (PairedPrefix.targetTail s i) ∧
      endM n=PairedPrefix.nextEnd s i ∧ cutM n=Z∧accM n=Z:=by
  dsimp only
  have m:=prefixRawMeta s i d h live
  dsimp only at m
  have p:=SmallPadding.padProper leafCheckPR (prefixRaw s i d) Z (PairedPrefix.targetTail s i)
    Z (PairedPrefix.childTail s i) m.1 m.2.1
    (.inr ⟨rfl,PairedPrefix.targetRoom s i d h live⟩) (fun e=>False.elim (notLT _ e))
  dsimp only at p
  exact ⟨p.1,p.2.1,p.2.2.1.trans m.2.2.1,p.2.2.2.1.trans m.2.2.2.1,p.2.2.2.2.trans m.2.2.2.2⟩

private theorem prefixSelectedCap (s i d C:M)(h:PairedPrefix.Valid s d)(live:PairedPrefix.Live s i)
    (hc:coreCap leafCapPR (prefixNodeM s d)≤ₚC):coreCap leafCapPR (prefixSelected s i d)≤ₚC:=by
  exact SmallPadding.padCap leafCheckPR leafCapPR _ _ _ _ _ C
    (prefixSelectedMeta s i d h live).1 (prefixRawCap s i d C h live hc)

private theorem prefixNotTag (s i d:M)(h:PairedPrefix.Valid s d)(t:Nat)(h0:t≠0)(h2:t≠2)(h4:t≠4):rtag (PairedPrefix.ruleM s i)≠lit t:=by
  rcases PairedPrefix.ruleTagCases s i d h with e|e|e <;> rw [e]
  · exact nL 0 t (Ne.symm h0)
  · exact nL 2 t (Ne.symm h2)
  · exact nL 4 t (Ne.symm h4)

theorem prefixPointRaw (grow:PR 1)(gg:GrowLaw (M:=M) grow)(s i d:M)(h:PairedPrefix.Valid s d):
    let p:=prefixNodeM s d
    localPoint leafCheckPR leafCapPR grow p i
      (resultM (PairedPrefix.ruleM s i) (prefixSelected s i d) (PairedPrefix.receiptM s i))
      (resultM (PairedPrefix.ruleM s Z) (prefixSelected s Z d) (PairedPrefix.receiptM s Z)):=by
  dsimp only
  let p:=prefixNodeM s d
  let r:=PairedPrefix.ruleM s i
  let n:=prefixSelected s i d
  have fields:=prefixFields s d
  dsimp only at fields
  have capS:PairedPrefix.cap s≤ₚcoreCap leafCapPR p:=((prefixCoreCapBound s d _).mp (leR _)).2.2
  have st:stableRule r (PairedPrefix.ruleM s Z):=PairedPrefix.stableSelected s i Z
  apply (pointView _ _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨PairedPrefix.actualRuleShape s i d p h fields.2.1,st,?_,?_⟩
  · unfold resourceRule
    refine ⟨fun t=>leTrans (PairedPrefix.existentialWitnessCap s i d h t) capS,?_⟩
    intro t;exact False.elim (prefixNotTag s i d h 6 (by decide) (by decide) (by decide) t)
  · intro nz
    have live:PairedPrefix.Live s i:=nz
    have live0:PairedPrefix.Live s Z:=fun e=>nz (st.1.trans e)
    have m:=prefixSelectedMeta s i d h live
    have m0:=prefixSelectedMeta s Z d h live0
    dsimp only at m m0
    refine ⟨m.1,by rw [m.2.2.2.1,fields.2.2.2.1];exact leR _,by rw [m.2.2.2.2,fields.2.2.2.2.1];exact leR _,?_,?_,?_,?_⟩
    · apply (extrasOrdinary _ _ _ (prefixNotTag s i d h 7 (by decide) (by decide) (by decide)) (prefixNotTag s i d h 3 (by decide) (by decide) (by decide))).mpr
      rw [fields.2.1,m.2.2.1]
      exact (PairedPrefix.stepLocal s i d h live).2
    · rw [fields.2.2.1]
      unfold debt;rw [m.2.1]
      exact PairedPrefix.stepReceipt s i d (receiptBoundAt leafCapPR grow p i r) h live
    · exact leTrans (prefixSelectedCap s i d _ h live (capMaxLeft _ _ _)) (capAfterFloor _ _ gg _ _ _)
    · intro _
      exact m.2.1.trans ((congrArg (rank Z) (PairedPrefix.targetTailStable s i Z d h live)).trans m0.2.1.symm)

theorem prefixPoint (grow:PR 1)(gg:GrowLaw (M:=M) grow)(s i d:M)(h:PairedPrefix.Valid s d):
    let p:=prefixNodeM s d
    localPoint leafCheckPR leafCapPR grow p i
      (resultM (at2 rulePR p i) (at2 predPR p i) (at2 receiptPR p i))
      (resultM (at2 rulePR p Z) (at2 predPR p Z) (at2 receiptPR p Z)):=by
  dsimp only
  have a:=prefixResult s i d
  have b:=prefixResult s Z d
  dsimp only at a b
  rw [a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2]
  exact prefixPointRaw grow gg s i d h

#print axioms prefixPoint
end PALogic.Spec.PA.Signed.Preproof.CompleteSource
