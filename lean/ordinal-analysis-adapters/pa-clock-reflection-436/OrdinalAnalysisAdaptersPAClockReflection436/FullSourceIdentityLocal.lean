import OrdinalAnalysisAdaptersPAClockReflection436.ResourceIdentityLocalRule
import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceIdentity
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceCapRead
import OrdinalAnalysisAdaptersPAClockReflection436.SourcePaddingCap
import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Preproof.FullSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof PALogic.Spec.PA.Signed.ResourceIdentity
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem ne (n m:Nat)(h:n≠m):(lit n:M)≠lit m:=fun e=>h (litInjective _ _ e)

theorem identityChildRead {k:Nat}(s i d:PR k)(v:Fin k→M):
    eval (UnifiedSource.identityChild s i d) v=UnifiedSource.identityEqualChild (eval s v) (eval i v) (eval d v):=by
  unfold UnifiedSource.identityChild UnifiedSource.identityEqualChild UnifiedSource.identityRawChild
  simp only [eqIfE',constE,oneE,twoE,fE,UnifiedSource.leafNodeRead,SmallPadding.padRead,Equations.zero]
  simp only [←UnifiedSource.leafRead]
  change (if F (ResourceIdentity.ruleM (eval s v) (eval i v))=lit 1 then _
    else if F (ResourceIdentity.ruleM (eval s v) (eval i v))=lit 4 then _ else _)=_
  by_cases a:F (ResourceIdentity.ruleM (eval s v) (eval i v))=lit 1 <;>
    by_cases b:F (ResourceIdentity.ruleM (eval s v) (eval i v))=lit 4 <;> simp only [a,b,ne 4 1 (by decide),ne 1 4 (by decide),true_or,or_true,false_or,or_false,ite_true,ite_false] <;> rfl

theorem identityLeafCapBound (s d N:M):coreCap leafCapPR (UnifiedSource.leafM (lit 2) s d)≤ₚN↔
    MacroPrefix.crossBudget d≤ₚN∧crossBudget d≤ₚN∧ResourceIdentity.cap s≤ₚN:=by
  rw [oldCoreCapBound _ _ _ _ (fun m=>by cases m <;> exact ne _ _ (by decide)) (ne 2 10 (by decide))]
  unfold UnifiedSource.endOf UnifiedSource.ownCap
  simp only [show (lit 2:M)≠Z from ne 2 0 (by decide),show (lit 2:M)≠O from ne 2 1 (by decide),ite_false,ite_true]
  constructor
  · intro b;exact ⟨b.1,b.2.1,b.2.2.2⟩
  · intro b;exact ⟨b.1,b.2.1,((capBounds _ _).mp b.2.2).1,b.2.2⟩

theorem identityRawCutAcc (s i d:M)(h:Valid s):
    cutM (UnifiedSource.identityRawChild s i d)=Z∧accM (UnifiedSource.identityRawChild s i d)=Z:=by
  unfold UnifiedSource.identityRawChild
  by_cases t:nextKind s i=O
  · rw [ite_eq_left t,UnifiedSource.resourceOutput s i h t]
    exact ⟨(resourceLeafFields _).2.2.2.1,(resourceLeafFields _).2.2.2.2.1⟩
  · rw [ite_eq_right t]
    have f:=UnifiedSource.fields (lit 2:M) (nextPayload s i) d
    rw [f.2.2.2.1,f.2.2.2.2.1,UnifiedSource.cutOf,ite_eq_left rfl]
    exact ⟨rfl,rfl⟩

theorem identityEqualCutAcc (s i d:M)(h:Valid s)(live:NormalizedIdentity.Live s i):
    cutM (UnifiedSource.identityEqualChild s i d)=Z∧accM (UnifiedSource.identityEqualChild s i d)=Z:=by
  have raw:=identityRawCutAcc s i d h
  unfold UnifiedSource.identityEqualChild
  by_cases t:F (ResourceIdentity.ruleM s i)=lit 1∨F (ResourceIdentity.ruleM s i)=lit 4
  · rw [ite_eq_left t]
    have r:=UnifiedSource.identityRawProper s i d h live
    have eq:=equalCoordinates s i h live t
    have pd:=SmallPadding.padProper UnifiedSource.leafCheckPR _ Z (commonTail s i) Z (childTail s i) r.1
      (r.2.1.trans eq.1) (.inr ⟨rfl,eq.2.1⟩) (fun h=>False.elim (notLT _ h))
    exact ⟨pd.2.2.2.1.trans raw.1,pd.2.2.2.2.trans raw.2⟩
  · rw [ite_eq_right t];exact raw

theorem identityRawCap (s i d N:M)(h:Valid s)(live:NormalizedIdentity.Live s i)
    (hc:coreCap leafCapPR (UnifiedSource.leafM (lit 2) s d)≤ₚN)(hi:i≤ₚN):
    coreCap leafCapPR (UnifiedSource.identityRawChild s i d)≤ₚN:=by
  have b:=(identityLeafCapBound _ _ _).mp hc
  unfold UnifiedSource.identityRawChild
  by_cases t:nextKind s i=O
  · rw [ite_eq_left t]
    have raw:=UnifiedSource.identityRawProper s i d h live
    unfold UnifiedSource.identityRawChild at raw
    rw [ite_eq_left t] at raw
    have p:=FullSource.oldCore _ raw.1
    have v:=resourceChildCap s i N h live t b.2.2 hi
    have q:at1 tag (nextPayload s i)=lit 1:=by rw [UnifiedSource.resourceOutput s i h t];exact (resourceLeafFields _).1
    rw [capResource leafCapPR leafCheckPR _ p q]
    exact (normMaxLe _ _ _).mpr v
  · rw [ite_eq_right t]
    have z:nextKind s i=Z:=(kindCases s i h).resolve_right t
    exact (identityLeafCapBound _ _ _).mpr ⟨b.1,b.2.1,identityChildCap s i N h live z b.2.2 hi⟩

theorem identityEqualCap (s i d N:M)(h:Valid s)(live:NormalizedIdentity.Live s i)
    (hc:coreCap leafCapPR (UnifiedSource.leafM (lit 2) s d)≤ₚN)(hi:i≤ₚN):
    coreCap leafCapPR (UnifiedSource.identityEqualChild s i d)≤ₚN:=by
  have raw:=identityRawCap s i d N h live hc hi
  have pf:=FullSource.oldCore _ (UnifiedSource.identityEqualProper s i d Z h live).1
  unfold UnifiedSource.identityEqualChild at pf ⊢
  by_cases t:F (ResourceIdentity.ruleM s i)=lit 1∨F (ResourceIdentity.ruleM s i)=lit 4
  · rw [ite_eq_left t] at pf ⊢;exact SmallPadding.padCap _ _ _ _ _ _ _ _ pf raw
  · rw [ite_eq_right t];exact raw

/-- Every actual resource-aware identity leaf satisfies the same
proper localPoint contract used by the shared I/R/E dispatcher.
The original rule, padded rank, paid receipt, and latent resource
cap are all checked in arbitrary PRA models. -/
theorem identityLocalPoint (grow:PR 1)(gg:GrowLaw (M:=M) grow)(s i d:M)(h:Valid s):
    localPoint leafCheckPR leafCapPR grow (UnifiedSource.leafM (lit 2) s d) i
      (resultM (finalRule s i) (UnifiedSource.identityEqualChild s i d) (equalReceipt s i))
      (resultM (finalRule s Z) (UnifiedSource.identityEqualChild s Z d) (equalReceipt s Z)):=by
  let q:=UnifiedSource.leafM (lit 2) s d
  let r:=finalRule s i
  let n:=UnifiedSource.identityEqualChild s i d
  have f:=UnifiedSource.fields (lit 2:M) s d
  have endq:Preproof.endM q=NormalizedIdentity.endM s:=by
    rw [f.2.1,UnifiedSource.endOf,ite_eq_right (show (lit 2:M)≠Z from ne 2 0 (by decide)),ite_eq_right (show (lit 2:M)≠O from ne 2 1 (by decide)),ite_eq_left rfl]
  have ordq:ordM q=NormalizedIdentity.rankM s:=by
    rw [f.2.2.1,UnifiedSource.ordOf,ite_eq_right (show (lit 2:M)≠Z from ne 2 0 (by decide)),ite_eq_right (show (lit 2:M)≠O from ne 2 1 (by decide)),ite_eq_left rfl]
  apply (pointView _ _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨actualRuleShape s i q h endq,actualStableRule s i Z h,actualResourceRule _ s i q h endq,?_⟩
  intro nz
  have live:=liveOfRule s i h nz
  have e:=UnifiedSource.identityEqualProper s i d (receiptBound leafCapPR q i) h live
  have ca:=identityEqualCutAcc s i d h live
  refine ⟨oldCore _ e.1,?_,?_,?_,?_,?_,?_⟩
  · rw [ca.1];exact leZ _
  · rw [ca.2];exact leZ _
  · rw [e.2.2.1,endq]
    have loc:=properStepLocal s i h live
    dsimp only at loc
    have eq:finalRule s i=properRule s i:=finalRuleLive _ _ (by rwa [finalRuleTag] at nz)
    rw [eq]
    by_cases t:F (properRule s i)=lit 3
    · rw [ite_eq_left t] at loc
      apply (extrasUniversal _ _ _ t).mpr
      intro a ha
      obtain e|e|e:=by simpa only [memberCons] using loc.2 a ha
      · exact (memberCons _ _ _).mpr (.inr ((memberCons _ _ _).mpr (.inl e)))
      · exact (memberCons _ _ _).mpr (.inl e)
      · exact (memberCons _ _ _).mpr (.inr ((memberCons _ _ _).mpr (.inr e)))
    · rw [ite_eq_right t] at loc
      have n7:rtag (properRule s i)≠lit 7:=by
        intro h7
        have sh:=actualRuleShape s i q h endq
        -- The identity principal has only tags 0 through 5.
        rw [eq] at nz
        have tag7:=h7
        change F (properRule s i)=lit 7 at tag7
        rw [(properRuleFields _ _).1] at tag7
        rcases NormalizedIdentity.casesValid s h.1 with ⟨p,hp,rfl⟩|⟨p,j,hp,t',rfl⟩
        · rw [ruleTagNormal] at tag7
          have tags:=(Identity.localIdentityRule p i hp (by rw [tag7];exact Equations.nz _)).2.2.1
          rw [tag7] at tags
          rcases tags with z|z|z|z|z <;> first | exact False.elim (ne 7 1 (by decide) z) | exact False.elim (ne 7 2 (by decide) z) | exact False.elim (ne 7 3 (by decide) z) | exact False.elim (ne 7 4 (by decide) z) | exact False.elim (ne 7 5 (by decide) z)
        · rw [ruleTagPending] at tag7;exact False.elim (ne 2 7 (by decide) tag7)
      exact (extrasOrdinary _ _ _ n7 t).mpr loc.2
  · unfold debt
    rw [finalRuleTag,ordq]
    exact promoteReceipt e.2.2.2 (receiptBoundAtLeft _ _ _ _ _)
  · exact leTrans (identityEqualCap s i d _ h live (capMaxLeft _ _ _) (capMaxRight _ _ _)) (capAfterFloor _ _ gg _ _ _)
  · intro nonUniversal
    have live0:rtag (finalRule s Z)≠Z:=by rw [finalRuleTag];rw [finalRuleTag] at nz;rw [←rawTagStable s i Z h];exact nz
    have l0:=liveOfRule s Z h live0
    rw [e.2.1,(UnifiedSource.identityEqualProper s Z d Z h l0).2.1]
    exact actualEqualRankStable s i Z h nz nonUniversal

#print axioms identityChildRead
#print axioms identityLocalPoint
end PALogic.Spec.PA.Signed.Preproof.FullSource
