import OrdinalAnalysisAdaptersPAClockReflection436.ResourceIdentityFinalRule
import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.ResourceIdentity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof PALogic.Spec.PA.Signed.NormalizedIdentity
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem ne (n m:Nat)(h:n≠m):(lit n:M)≠lit m:=fun e=>h (litInjective _ _ e)

private theorem principalValid (p:M)(hp:Identity.identityAdmitted p):signedValid (Identity.selectedPrincipal p):=by
  rw [Identity.selectedPrincipalExact]
  split
  · exact (validPos _).mpr ((Identity.identityAdmittedExact _).mp hp).1
  · exact (validNeg _).mpr ((Identity.identityAdmittedExact _).mp hp).1

theorem normalRuleFields (p i:M)(nz:F (Identity.ruleM p i)≠Z):
    let r:=finalRule (normalM p) i
    let t:=F (Identity.ruleM p i)
    rtag r=t∧rprincipal r=Identity.selectedPrincipal p∧
      rwitness r=(if t=lit 2 then Z else Identity.branchWitness p i)∧
      rbranch r=(if nextKind (normalM p) i=O then included (Identity.branchWitness p i) else at2 Identity.selectBranchPR p i):=by
  dsimp only
  have old:=ruleTagNormal p i
  rw [finalRuleLive _ _ (old.symm ▸ nz)]
  have pf:=properRuleFields (normalM p) i
  simp only [rtag,rprincipal,rwitness,rbranch]
  rw [pf.1,pf.2.1,pf.2.2.1,pf.2.2.2,old,(normalFields p).1]
  rw [ruleExact]
  by_cases k:nextKind (normalM p) i=O
  · rw [ite_eq_left k,ite_eq_left k,(normalFields p).2.1]
    simp only [viewM,fstPair,sndPair]
    trivial
  · rw [ite_eq_right k,ite_eq_right k,NormalizedIdentity.ruleNormal]
    simp only [viewM,fstPair,sndPair]
    trivial

theorem pendingRuleFields (p j i:M):
    let r:=finalRule (pendingM p j) i
    rtag r=lit 2∧rprincipal r=Identity.selectedPrincipal p∧rwitness r=O∧rbranch r=G (G (Identity.ruleM p j)):=by
  dsimp only
  have t:=ruleTagPending p j i
  rw [finalRuleLive _ _ (by rw [t];exact Equations.nz _)]
  have pf:=properRuleFields (pendingM p j) i
  simp only [rtag,rprincipal,rwitness,rbranch]
  rw [pf.1,pf.2.1,pf.2.2.1,pf.2.2.2,t,ite_eq_left rfl,(pendingFields p j).1]
  rw [ruleExact,nextKindPending,ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm),NormalizedIdentity.rulePending]
  simp only [viewM,fstPair,sndPair,and_self]

private theorem rawView (p i:M)(hp:Identity.identityAdmitted p)(nz:F (Identity.ruleM p i)≠Z):
    let A:=Identity.selectedPrincipal p
    let w:=Identity.branchWitness p i
    Identity.ruleM p i=principalM A w∧viewTag A Z=F (Identity.ruleM p i):=by
  dsimp only
  have r:=(Identity.localIdentityRule p i hp nz).2.1
  refine ⟨r,?_⟩
  rw [viewTagInvariant _ Z (Identity.branchWitness p i),viewTag,←r]

private theorem phaseOneTag4 (p i:M)(hp:Identity.identityAdmitted p)(tag:F (Identity.ruleM p i)=lit 4):
    Identity.phM p=O:=by
  have old:=(Identity.identityAdmittedExact _).mp hp
  rcases old.2.2.2.1 with z|o
  · have nz:F (Identity.ruleM p i)≠Z:=by rw [tag];exact Equations.nz _
    rw [Identity.ruleAtZero p i z] at nz tag
    have ts:=principalPosTags _ _ nz
    rw [tag] at ts
    rcases ts with t|t|t <;> first | exact False.elim (ne 4 2 (by decide) t) | exact False.elim (ne 4 3 (by decide) t) | exact False.elim (ne 4 5 (by decide) t)
  · exact o

private theorem fixedCase (A t w i:M)(pc:PrincipalCase A t)
    (h:t=O∨t=lit 2∨t=lit 5):principalM A w=principalM A i:=by
  cases pc with
  | impPos a b => rw [principalImpPos,principalImpPos]
  | impNeg a b => rw [principalImpNeg,principalImpNeg]
  | notPos a => rw [principalNegPos,principalNegPos]
  | notNeg a => rw [principalNegNeg,principalNegNeg]
  | allPos x a =>
    rcases h with z|z|z
    · exact False.elim (ne 3 1 (by decide) z)
    · exact False.elim (ne 3 2 (by decide) z)
    · exact False.elim (ne 3 5 (by decide) z)
  | allNeg x a =>
    rcases h with z|z|z
    · exact False.elim (ne 4 1 (by decide) z)
    · exact False.elim (ne 4 2 (by decide) z)
    · exact False.elim (ne 4 5 (by decide) z)

private theorem fixedPrincipal (p i j:M)(hp:Identity.identityAdmitted p)(nz:F (Identity.ruleM p i)≠Z)
    (tag:F (Identity.ruleM p i)=O∨F (Identity.ruleM p i)=lit 2∨F (Identity.ruleM p i)=lit 5):
    Identity.ruleM p i=principalM (Identity.selectedPrincipal p) j:=by
  have rv:=rawView p i hp nz
  have pc:=principalCases (Identity.selectedPrincipal p) (Identity.branchWitness p i) (principalValid _ hp)
    (show viewTag (Identity.selectedPrincipal p) (Identity.branchWitness p i)≠Z from by rw [viewTag,←rv.1];exact nz)
  have ht:viewTag (Identity.selectedPrincipal p) (Identity.branchWitness p i)=F (Identity.ruleM p i):=by rw [viewTag,←rv.1]
  rw [rv.1]
  exact fixedCase _ _ _ _ pc (by rw [ht];exact tag)

private theorem normalShape (p i q:M)(hp:Identity.identityAdmitted p)(hv:Valid (normalM p))
    (endEq:Preproof.endM q=NormalizedIdentity.endM (normalM p))(nz:F (Identity.ruleM p i)≠Z):
    ruleShape q i (finalRule (normalM p) i):=by
  let A:=Identity.selectedPrincipal p
  let w:=Identity.branchWitness p i
  let t:=F (Identity.ruleM p i)
  have fs:=normalRuleFields p i nz
  have rv:=rawView p i hp nz
  have v:=principalValid p hp
  have tags: t=O∨t=lit 2∨t=lit 3∨t=lit 4∨t=lit 5:=(Identity.localIdentityRule p i hp nz).2.2.1
  have n7:t≠lit 7:=by rcases tags with z|z|z|z|z <;> rw [z] <;> first | exact ne 1 7 (by decide) | exact ne 2 7 (by decide) | exact ne 3 7 (by decide) | exact ne 4 7 (by decide) | exact ne 5 7 (by decide)
  have n6:t≠lit 6:=by rcases tags with z|z|z|z|z <;> rw [z] <;> first | exact ne 1 6 (by decide) | exact ne 2 6 (by decide) | exact ne 3 6 (by decide) | exact ne 4 6 (by decide) | exact ne 5 6 (by decide)
  unfold ruleShape
  rw [fs.1,ite_eq_right nz,ite_eq_right n7,ite_eq_right n6]
  refine ⟨⟨fs.2.1.symm ▸ v,?_,?_⟩,?_⟩
  · rw [fs.2.1,endEq,NormalizedIdentity.endNormal];exact (Identity.localIdentityRule p i hp nz).1
  · rw [fs.2.1,fs.1];exact rv.2
  rw [fs.2.1,fs.2.2.1,fs.2.2.2,nextKindNormal]
  rcases tags with z|z|z|z|z
  · change F (Identity.ruleM p i)=O at z
    simp only [z,show (O:M)≠lit 4 from ne 1 4 (by decide),false_and,ite_false,ite_true,
      show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
    rw [Identity.selectBranchExact,z,ite_eq_left rfl,branchOfExact]
    have rr:=fixedPrincipal p i i hp nz (.inl z)
    have tag:viewTag A i=O:=by rw [viewTag,←rr];exact z
    rw [tag,ite_eq_left rfl,rr];rfl
  · change F (Identity.ruleM p i)=lit 2 at z
    simp only [z,ne 2 4 (by decide),show (lit 2:M)≠O from ne 2 1 (by decide),false_and,ite_false,ite_true,
      show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
    rw [Identity.selectBranchExact,z,ite_eq_right (show (lit 2:M)≠O from ne 2 1 (by decide))]
    exact .inl (by rw [fixedPrincipal p i Z hp nz (.inr (.inl z))];rfl)
  · change F (Identity.ruleM p i)=lit 3 at z
    simp only [z,ne 3 4 (by decide),ne 3 2 (by decide),show (lit 3:M)≠O from ne 3 1 (by decide),
      false_and,ite_false,ite_true,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
    rw [Identity.selectBranchExact,z,ite_eq_right (show (lit 3:M)≠O from ne 3 1 (by decide))]
    have wi:w=i:=by
      have q:=universalWitnessExact (normalM p) i hv (by rw [ruleTagNormal,z])
      rw [ruleExact,nextKindNormal] at q
      simp only [z,ne 3 4 (by decide),false_and,ite_false,show (Z:M)≠O from fun e=>Equations.nz _ e.symm,
        NormalizedIdentity.ruleNormal,viewM,sndPair,fstPair] at q
      exact q
    refine ⟨wi,?_⟩
    change Identity.branchWitness p i=i at wi
    rw [rv.1,wi];rfl
  · change F (Identity.ruleM p i)=lit 4 at z
    simp only [z,show (lit 4:M)≠O from ne 4 1 (by decide),ne 4 2 (by decide),ne 4 3 (by decide),
      eq_self,true_and,ite_true,ite_false]
    by_cases iz:i=Z
    · rw [iz,ite_eq_left rfl,ite_eq_left rfl,condZ]
    · rw [ite_eq_right iz,ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm),condNZ iz,Identity.selectBranchExact,z,ite_eq_right (show (lit 4:M)≠O from ne 4 1 (by decide)),rv.1];rfl
  · change F (Identity.ruleM p i)=lit 5 at z
    simp only [z,ne 5 4 (by decide),ne 5 2 (by decide),ne 5 3 (by decide),show (lit 5:M)≠O from ne 5 1 (by decide),
      false_and,ite_false,ite_true,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
    rw [Identity.selectBranchExact,z,ite_eq_right (show (lit 5:M)≠O from ne 5 1 (by decide)),fixedPrincipal p i Z hp nz (.inr (.inr z))];rfl

private theorem pendingShape (p j i q:M)(hp:Identity.identityAdmitted p)(t:F (Identity.ruleM p j)=lit 2)
    (endEq:Preproof.endM q=NormalizedIdentity.endM (pendingM p j)):
    ruleShape q i (finalRule (pendingM p j) i):=by
  have fs:=pendingRuleFields p j i
  have nz:F (Identity.ruleM p j)≠Z:=by rw [t];exact Equations.nz _
  have rv:=rawView p j hp nz
  unfold ruleShape
  rw [fs.1,ite_eq_right (show (lit 2:M)≠Z from ne 2 0 (by decide)),ite_eq_right (ne 2 7 (by decide)),ite_eq_right (ne 2 6 (by decide))]
  refine ⟨⟨fs.2.1.symm ▸ principalValid p hp,?_,?_⟩,?_⟩
  · rw [fs.2.1,endEq,NormalizedIdentity.endPending]
    exact memberTail _ _ _ (Identity.localIdentityRule p j hp nz).1
  · rw [fs.2.1,fs.1,rv.2,t]
  · rw [fs.2.1,fs.2.2.2,ite_eq_right (show (lit 2:M)≠O from ne 2 1 (by decide)),ite_eq_left rfl]
    exact .inr (by rw [fixedPrincipal p j Z hp nz (.inr (.inl t))];rfl)

theorem actualRuleShape (s i q:M)(h:Valid s)(endEq:Preproof.endM q=NormalizedIdentity.endM s):
    ruleShape q i (finalRule s i):=by
  by_cases t:rtag (finalRule s i)=Z
  · apply (tagTerminalShape _ _ _ t).mpr
    have a:=terminalRuleLiteral s i h t
    rw [←endEq] at a
    exact .inl a
  · have a:=t
    rw [finalRuleTag] at a
    rcases NormalizedIdentity.casesValid s h.1 with ⟨p,hp,rfl⟩|⟨p,j,hp,t',rfl⟩
    · rw [ruleTagNormal] at a
      exact normalShape _ _ _ hp h endEq a
    · exact pendingShape _ _ _ _ hp t' endEq

private theorem rawAll (p i:M)(hp:Identity.identityAdmitted p):
    Identity.ruleM p i=principalM (Identity.selectedPrincipal p) (Identity.branchWitness p i):=by
  have h:=(Identity.identityAdmittedExact _).mp hp
  rcases h.2.2.2.1 with z|o
  · rw [Identity.ruleAtZero _ _ z,Identity.selectedPrincipalExact,Identity.branchWitnessExact,ite_eq_left z,ite_eq_left z]
  · rw [Identity.ruleAtOne _ _ o,Identity.selectedPrincipalExact,Identity.branchWitnessExact,o,ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_right (show (O:M)≠Z from Equations.nz _)]

theorem rawTagStable (s i j:M)(h:Valid s):F (ResourceIdentity.ruleM s i)=F (ResourceIdentity.ruleM s j):=by
  rcases NormalizedIdentity.casesValid s h.1 with ⟨p,hp,rfl⟩|⟨p,k,hp,t,rfl⟩
  · rw [ruleTagNormal,ruleTagNormal,rawAll p i hp,rawAll p j hp]
    exact viewTagInvariant _ _ _
  · rw [ruleTagPending,ruleTagPending]

theorem actualStableRule (s i j:M)(h:Valid s):stableRule (finalRule s i) (finalRule s j):=by
  have t:=rawTagStable s i j h
  unfold stableRule
  rw [finalRuleTag,finalRuleTag]
  refine ⟨t,?_,?_,?_⟩
  · intro nz _
    have nj:F (ResourceIdentity.ruleM s j)≠Z:=t ▸ nz
    rcases NormalizedIdentity.casesValid s h.1 with ⟨p,hp,rfl⟩|⟨p,k,hp,u,rfl⟩
    · rw [ruleTagNormal] at nz nj
      exact (normalRuleFields p i nz).2.1.trans (normalRuleFields p j nj).2.1.symm
    · exact (pendingRuleFields p k i).2.1.trans (pendingRuleFields p k j).2.1.symm
  · intro tag
    rcases NormalizedIdentity.casesValid s h.1 with ⟨p,hp,rfl⟩|⟨p,k,hp,u,rfl⟩
    · have ti:F (Identity.ruleM p i)=lit 4:=by rwa [ruleTagNormal] at tag
      have tj:F (Identity.ruleM p j)=lit 4:=by rw [ruleTagNormal,ruleTagNormal] at t;exact t.symm.trans ti
      have ni:F (Identity.ruleM p i)≠Z:=by rw [ti];exact Equations.nz _
      have nj:F (Identity.ruleM p j)≠Z:=by rw [tj];exact Equations.nz _
      have ph:=phaseOneTag4 _ _ hp ti
      rw [(normalRuleFields p i ni).2.2.1,(normalRuleFields p j nj).2.2.1,ti,tj,ite_eq_right (ne 4 2 (by decide)),ite_eq_right (ne 4 2 (by decide)),
        Identity.branchWitnessExact,Identity.branchWitnessExact,ph,ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_right (show (O:M)≠Z from Equations.nz _)]
    · rw [ruleTagPending] at tag;exact False.elim (ne 2 4 (by decide) tag)
  · intro tag
    rcases NormalizedIdentity.casesValid s h.1 with ⟨p,hp,rfl⟩|⟨p,k,hp,u,rfl⟩
    · rw [ruleTagNormal] at tag
      have ni:F (Identity.ruleM p i)≠Z:=by rcases tag with e|e <;> rw [e] <;> exact Equations.nz _
      rw [ruleTagNormal,ruleTagNormal] at t
      have nj:=t ▸ ni
      have no4:F (Identity.ruleM p i)≠lit 4:=by rcases tag with z|z <;> rw [z] <;> first | exact ne 2 4 (by decide) | exact ne 5 4 (by decide)
      have no4j:=t ▸ no4
      have n1:F (Identity.ruleM p i)≠O:=by rcases tag with z|z <;> rw [z] <;> first | exact ne 2 1 (by decide) | exact ne 5 1 (by decide)
      have n1j:=t ▸ n1
      rw [(normalRuleFields p i ni).2.2.2,(normalRuleFields p j nj).2.2.2,nextKindNormal,nextKindNormal]
      simp only [no4,no4j,false_and,ite_false,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
      rw [Identity.selectBranchExact,Identity.selectBranchExact,ite_eq_right n1,ite_eq_right n1j,
        fixedPrincipal p i Z hp ni (.inr tag),fixedPrincipal p j Z hp nj (.inr (t ▸ tag))]
    · exact (pendingRuleFields p k i).2.2.2.trans (pendingRuleFields p k j).2.2.2.symm

theorem liveOfRule (s i:M)(h:Valid s)(nz:rtag (finalRule s i)≠Z):NormalizedIdentity.Live s i:=by
  rw [finalRuleTag] at nz
  rcases NormalizedIdentity.casesValid s h.1 with ⟨p,hp,rfl⟩|⟨p,j,hp,t,rfl⟩
  · rw [ruleTagNormal] at nz;exact (liveNormal p i).mpr nz
  · exact livePending _ _ _

theorem actualResourceRule (cap:PR 1)(s i q:M)(h:Valid s)(endEq:Preproof.endM q=NormalizedIdentity.endM s):
    resourceRule cap q (finalRule s i):=by
  unfold resourceRule
  refine ⟨?_,?_⟩
  · intro t
    have z:=t;rw [finalRuleTag] at z
    rw [finalRuleLive _ _ (by rw [z];exact Equations.nz _),rwitness,(properRuleFields _ _).2.2.2,ite_eq_right (by rw [z];exact ne 4 2 (by decide))]
    exact leTrans (existentialWitnessBound s i h z) (by rw [←endEq];exact coreCapEnd _ _)
  · intro t
    have z:=t;rw [finalRuleTag] at z
    rcases NormalizedIdentity.casesValid s h.1 with ⟨p,hp,rfl⟩|⟨p,j,hp,t',rfl⟩
    · rw [ruleTagNormal] at z
      have nz:F (Identity.ruleM p i)≠Z:=by rw [z];exact Equations.nz _
      have tags:=(Identity.localIdentityRule p i hp nz).2.2.1
      rw [z] at tags
      rcases tags with e|e|e|e|e <;> first | exact False.elim (ne 6 1 (by decide) e) | exact False.elim (ne 6 2 (by decide) e) | exact False.elim (ne 6 3 (by decide) e) | exact False.elim (ne 6 4 (by decide) e) | exact False.elim (ne 6 5 (by decide) e)
    · rw [ruleTagPending] at z;exact False.elim (ne 2 6 (by decide) z)

private theorem countNodeIrrelevant (ph a w w' i j:M):
    Identity.countM (Identity.nodeM ph a w i)=Identity.countM (Identity.nodeM ph a w' j):=by
  rw [Identity.countExact,Identity.countExact,(Identity.nodeFields _ _ _ _).1,(Identity.nodeFields _ _ _ _).1,
    (Identity.nodeFields _ _ _ _).2.1,(Identity.nodeFields _ _ _ _).2.1]

private theorem countNextStable (p i j:M)(hp:Identity.identityAdmitted p)
    (tag:F (Identity.ruleM p i)=lit 2∨F (Identity.ruleM p i)=lit 5):
    Identity.countM (Identity.nextM p i)=Identity.countM (Identity.nextM p j):=by
  have ni:F (Identity.ruleM p i)≠Z:=by rcases tag with t|t <;> rw [t] <;> exact Equations.nz _
  have n1:F (Identity.ruleM p i)≠O:=by rcases tag with t|t <;> rw [t] <;> first | exact ne 2 1 (by decide) | exact ne 5 1 (by decide)
  have rr:=fixedPrincipal p i (Identity.branchWitness p j) hp ni (.inr tag)
  rw [←rawAll p j hp] at rr
  have nj:F (Identity.ruleM p j)≠Z:=rr ▸ ni
  rw [Identity.nextExact,Identity.nextExact,ite_eq_right ni,ite_eq_right nj,←rr]
  by_cases ph:Identity.phM p=Z
  · rw [ite_eq_left ph,ite_eq_left ph]
    exact countNodeIrrelevant _ _ _ _ _ _
  · rw [ite_eq_right ph,ite_eq_right ph,ite_eq_right n1,ite_eq_right n1]

theorem actualEqualRankStable (s i j:M)(h:Valid s)(live:rtag (finalRule s i)≠Z)(nonUniversal:rtag (finalRule s i)≠lit 3):
    equalRank s i=equalRank s j:=by
  rw [finalRuleTag] at live nonUniversal
  have tag:=rawTagStable s i j h
  by_cases binary:F (ResourceIdentity.ruleM s i)=lit 1∨F (ResourceIdentity.ruleM s i)=lit 4
  · exact binaryRankEqual _ _ _ h binary
  · have binaryj:F (ResourceIdentity.ruleM s j)≠lit 1∧F (ResourceIdentity.ruleM s j)≠lit 4:=by
      rw [←tag];exact ⟨fun e=>binary (.inl e),fun e=>binary (.inr e)⟩
    rw [equalRankExact,equalRankExact,ite_eq_right binary,ite_eq_right (fun e=>e.elim binaryj.1 binaryj.2),nextRankExact,nextRankExact]
    rcases NormalizedIdentity.casesValid s h.1 with ⟨p,hp,rfl⟩|⟨p,k,hp,t,rfl⟩
    · have ztag:=ruleTagNormal p i
      rw [ruleTagNormal,ruleTagNormal] at tag
      rw [ztag] at live nonUniversal binary
      have ts:=(Identity.localIdentityRule p i hp live).2.2.1
      have small:F (Identity.ruleM p i)=lit 2∨F (Identity.ruleM p i)=lit 5:=by
        rcases ts with z|z|z|z|z
        · exact False.elim (binary (.inl z))
        · exact .inl z
        · exact False.elim (nonUniversal z)
        · exact False.elim (binary (.inr z))
        · exact .inr z
      have zero_i:nextKind (normalM p) i=Z:=by rw [nextKindNormal,ite_eq_right (fun e=>binary (.inr e.1))]
      have zero_j:nextKind (normalM p) j=Z:=by rw [nextKindNormal,←tag,ite_eq_right (fun e=>binary (.inr e.1))]
      have ne_i:nextKind (normalM p) i≠O:=by rw [zero_i];exact fun e=>Equations.nz _ e.symm
      have ne_j:nextKind (normalM p) j≠O:=by rw [zero_j];exact fun e=>Equations.nz _ e.symm
      rw [ite_eq_right ne_i,ite_eq_right ne_j,identityChildRank _ _ h zero_i,identityChildRank _ _ h zero_j,nextNormal,nextNormal,←tag]
      have count:=countNextStable p i j hp small
      by_cases t:F (Identity.ruleM p i)=lit 2
      · rw [ite_eq_left t,ite_eq_left t,rankPending,rankPending,count]
      · rw [ite_eq_right t,ite_eq_right t,rankNormal,rankNormal,count]
    · rw [nextKindPending,nextKindPending,ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm),ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm),nextPayloadPending,nextPayloadPending,nextPending,nextPending]

#print axioms actualRuleShape
#print axioms actualStableRule
#print axioms actualResourceRule
#print axioms actualEqualRankStable
end PALogic.Spec.PA.Signed.ResourceIdentity
