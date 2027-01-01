import OrdinalAnalysisAdaptersPAClockReflection436.PairedTargetStable
import OrdinalAnalysisAdaptersPAClockReflection436.SourcePaddingCap
import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.PairedProper
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

/-- Exact numerical wrapper facts needed by the proper paired reducer.
The outer source checker can extend its roster without reproving
the internal logical rule. The budget is an immutable source parameter. -/
structure WrapperContract (leaf capCode:PR 1)(wrap:M→M→M)(budget:M→M):Prop where
  proper : ∀ s d, Valid s → properCore leaf (wrap s d)
  fields : ∀ s d, Preproof.endM (wrap s d)=endM s∧ordM (wrap s d)=rankM s∧
    cutM (wrap s d)=Z∧accM (wrap s d)=Z
  capBound : ∀ s d N, coreCap capCode (wrap s d)≤ₚN↔budget d≤ₚN∧cap s≤ₚN

noncomputable def wrappedRaw (wrap:M→M→M)(s i d:M):M:=
  if nextKind s i=O then nextPayload s i else wrap (nextPayload s i) d

private theorem wrappedRawMeta (leaf capCode:PR 1)(wrap:M→M→M)(budget:M→M)
    (w:WrapperContract leaf capCode wrap budget)(s i d:M)(h:Valid s)(live:Live s i):
    let q:=wrappedRaw wrap s i d
    properCore leaf q ∧ ordM q=rank Z (childTail s i) ∧
      Preproof.endM q=nextEnd s i ∧ cutM q=Z ∧ accM q=Z := by
  dsimp only
  unfold wrappedRaw
  by_cases kind:nextKind s i=O
  · rw [ite_eq_left kind]
    exact resourceSuccessor leaf s i h kind
  · rw [ite_eq_right kind]
    have kg:nextKind s i=Z:=(nextKindCases s i h).resolve_right kind
    let n:=nextPayload s i
    have pn:=w.proper n d (nextValid s i h live kg)
    have f:=w.fields n d
    rw [childTailExact,ite_eq_right kind,nextEndExact,ite_eq_right kind]
    exact ⟨pn,f.2.1.trans (rankExact n),f.1,f.2.2.1,f.2.2.2⟩

private theorem resourceRawExact (wrap:M→M→M)(s i d:M)(h:Valid s)(kind:nextKind s i=O):
    ∃ n:M,wrappedRaw wrap s i d=ResourceIdentity.resourceLeaf n := by
  rcases casesValid s h with ⟨q,hq,rfl⟩|⟨q,j,hq,t,rfl⟩
  · unfold wrappedRaw
    rw [ite_eq_left kind,nextPayloadNormal,ite_eq_left kind]
    exact ⟨_,rfl⟩
  · rw [nextKindPending] at kind
    exact False.elim (Equations.nz _ kind.symm)

private theorem wrappedRawCap (leaf capCode:PR 1)(wrap:M→M→M)(budget:M→M)
    (w:WrapperContract leaf capCode wrap budget)(s i d C:M)(h:Valid s)(live:Live s i)
    (hc:coreCap capCode (wrap s d)≤ₚC)(hi:i≤ₚC):
    coreCap capCode (wrappedRaw wrap s i d)≤ₚC := by
  have b:=(w.capBound s d C).mp hc
  by_cases kind:nextKind s i=O
  · obtain ⟨n,e⟩:=resourceRawExact wrap s i d h kind
    have rawInfo:=wrappedRawMeta leaf capCode wrap budget w s i d h live
    dsimp only at rawInfo
    have rb:=nextEndCap s i C h live b.2 hi
    rw [←rawInfo.2.2.1] at rb
    have f:=ResourceIdentity.resourceLeafFields n
    have tag:tM (wrappedRaw wrap s i d)=lit 1:=by rw [e];exact f.1
    have dat:dM (wrappedRaw wrap s i d)=n:=by rw [e];exact f.2.2.2.2.2.1
    have mem:member (pairN (lit 3) n) (Preproof.endM (wrappedRaw wrap s i d)):=by
      rw [e,f.2.1]
      exact memberTail _ _ _ (memberHead _ _)
    have le:=resourceMemberBound _ _ mem
    rw [capResource capCode leaf _ rawInfo.1 tag,dat]
    exact (normMaxLe _ _ _).mpr ⟨rb,leTrans le rb⟩
  · unfold wrappedRaw
    rw [ite_eq_right kind]
    apply (w.capBound _ _ C).mpr
    exact ⟨b.1,nextCap s i C h live b.2 hi ((nextKindCases s i h).resolve_right kind)⟩

noncomputable def wrappedSelected (wrap:M→M→M)(s i d:M):M:=
  SmallPadding.padM (wrappedRaw wrap s i d) Z (targetTail s i) Z (childTail s i)

private theorem wrappedSelectedMeta (leaf capCode:PR 1)(wrap:M→M→M)(budget:M→M)
    (w:WrapperContract leaf capCode wrap budget)(s i d:M)(h:Valid s)(live:Live s i):
    let n:=wrappedSelected wrap s i d
    properCore leaf n ∧ ordM n=rank Z (targetTail s i) ∧
      Preproof.endM n=nextEnd s i ∧ cutM n=Z∧accM n=Z := by
  dsimp only
  have m:=wrappedRawMeta leaf capCode wrap budget w s i d h live
  dsimp only at m
  have p:=SmallPadding.padProper leaf (wrappedRaw wrap s i d) Z (targetTail s i)
    Z (childTail s i) m.1 m.2.1
    (.inr ⟨rfl,(targetRoom s i h live).1⟩) (fun e=>False.elim (notLT _ e))
  dsimp only at p
  exact ⟨p.1,p.2.1,p.2.2.1.trans m.2.2.1,p.2.2.2.1.trans m.2.2.2.1,p.2.2.2.2.trans m.2.2.2.2⟩

private theorem wrappedSelectedCap (leaf capCode:PR 1)(wrap:M→M→M)(budget:M→M)
    (w:WrapperContract leaf capCode wrap budget)(s i d C:M)(h:Valid s)(live:Live s i)
    (hc:coreCap capCode (wrap s d)≤ₚC)(hi:i≤ₚC):
    coreCap capCode (wrappedSelected wrap s i d)≤ₚC:=by
  exact SmallPadding.padCap leaf capCode _ _ _ _ _ C
    (wrappedSelectedMeta leaf capCode wrap budget w s i d h live).1
    (wrappedRawCap leaf capCode wrap budget w s i d C h live hc hi)

private theorem noTag67 (s i:M)(h:Valid s)(live:Live s i):
    rtag (ruleM s i)≠lit 6∧rtag (ruleM s i)≠lit 7:=by
  have sh:=liveShape s i h live
  dsimp only at sh
  have v:=sh.2.2.2
  constructor
  · intro e; rw [e] at v
    simp only [show (lit 6:M)≠O from nL 6 1 (by decide),nL 6 2 (by decide),nL 6 3 (by decide),nL 6 4 (by decide),nL 6 5 (by decide),ite_false] at v
  · intro e; rw [e] at v
    simp only [show (lit 7:M)≠O from nL 7 1 (by decide),nL 7 2 (by decide),nL 7 3 (by decide),nL 7 4 (by decide),nL 7 5 (by decide),ite_false] at v

/-- Actual padded paired-source local law. All computations in the
rule, selected child, target rank and receipt are the original PR
implementations. Only the outer numerical wrapper facts are supplied. -/
theorem wrappedPoint (leaf capCode grow:PR 1)(wrap:M→M→M)(budget:M→M)
    (w:WrapperContract leaf capCode wrap budget)(gg:GrowLaw (M:=M) grow)(s i d:M)(h:Valid s):
    let p:=wrap s d
    localPoint leaf capCode grow p i
      (resultM (ruleM s i) (wrappedSelected wrap s i d) (receiptM s i))
      (resultM (ruleM s Z) (wrappedSelected wrap s Z d) (receiptM s Z)):=by
  dsimp only
  let p:=wrap s d
  let r:=ruleM s i
  let n:=wrappedSelected wrap s i d
  have fields:=w.fields s d
  have capS:cap s≤ₚcoreCap capCode p:=((w.capBound s d _).mp (leR _)).2
  have st:stableRule r (ruleM s Z):=stableSelected s i Z h
  apply (pointView _ _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨actualRuleShape s i p h fields.1,st,?_,?_⟩
  · unfold resourceRule
    refine ⟨fun t=>leTrans (existentialWitnessCap s i h t) capS,?_⟩
    intro cut
    have live:Live s i:=by
      change rtag r≠Z
      rw [cut];exact nL 6 0 (by decide)
    exact False.elim ((noTag67 s i h live).1 cut)
  · intro nz
    have live:Live s i:=nz
    have live0:Live s Z:=fun e=>nz (st.1.trans e)
    have m:=wrappedSelectedMeta leaf capCode wrap budget w s i d h live
    have m0:=wrappedSelectedMeta leaf capCode wrap budget w s Z d h live0
    dsimp only at m m0
    have b:=stepLocal s i h live
    dsimp only at b
    refine ⟨m.1,by rw [m.2.2.2.1,fields.2.2.1];exact leR _,
      by rw [m.2.2.2.2,fields.2.2.2];exact leR _,?_,?_,?_,?_⟩
    · by_cases t:rtag r=lit 3
      · apply (extrasUniversal _ _ _ t).mpr
        rw [fields.1,m.2.2.1]
        have hpair:=b.2
        change (if rtag r=lit 3 then pairIntro (rbranch r) (absLit (rwitness r)) (endM s) (nextEnd s i)
          else unaryIntro (rbranch r) (endM s) (nextEnd s i)) at hpair
        rw [ite_eq_left t] at hpair
        intro a ha
        have z:=hpair a ha
        rw [memberCons,memberCons] at z ⊢
        rcases z with e|e|e
        · exact .inr (.inl e)
        · exact .inl e
        · exact .inr (.inr e)
      · apply (extrasOrdinary _ _ _ (noTag67 s i h live).2 t).mpr
        rw [fields.1,m.2.2.1]
        have hb:=b.2
        change (if rtag r=lit 3 then _ else unaryIntro (rbranch r) (endM s) (nextEnd s i)) at hb
        rw [ite_eq_right t] at hb
        exact hb
    · rw [fields.2.1]
      unfold debt
      rw [m.2.1]
      exact stepReceipt s i (receiptBoundAt capCode grow p i r) h live
    · exact leTrans (wrappedSelectedCap leaf capCode wrap budget w s i d _ h live
        (capMaxLeft _ _ _) (capMaxRight _ _ _)) (capAfterFloor _ _ gg _ _ _)
    · intro t
      exact m.2.1.trans ((congrArg (rank Z) (targetTailStable s i Z h live t)).trans m0.2.1.symm)
#print axioms wrappedPoint
end PALogic.Spec.PA.Signed.PairedProper
