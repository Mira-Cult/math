import OrdinalAnalysisAdaptersPAClockReflection436.MacroPrincipalValid
import OrdinalAnalysisAdaptersPAClockReflection436.MacroCanonicalReply
import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
namespace PALogic.Spec.PA.Signed.NormalizedMacro
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.MacroPrefix
open PALogic.Spec.PA.Signed.MacroPrefix.RawFamily
open PALogic.Spec.PA.Signed.Preproof
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem fixedCase (a t w j:M)(c:PrincipalCase a t)(h:t=O∨t=lit 2∨t=lit 5):
    PALogic.Spec.PA.Signed.principalM a w=PALogic.Spec.PA.Signed.principalM a j:=by
  cases c with
  | impPos a b => rw [principalImpPos,principalImpPos]
  | impNeg a b => rw [principalImpNeg,principalImpNeg]
  | notPos a => rw [principalNegPos,principalNegPos]
  | notNeg a => rw [principalNegNeg,principalNegNeg]
  | allPos x a => rcases h with t|t|t <;> first | exact False.elim (litNe 3 1 (by decide) t) | exact False.elim (litNe 3 2 (by decide) t) | exact False.elim (litNe 3 5 (by decide) t)
  | allNeg x a => rcases h with t|t|t <;> first | exact False.elim (litNe 4 1 (by decide) t) | exact False.elim (litNe 4 2 (by decide) t) | exact False.elim (litNe 4 5 (by decide) t)

private theorem fixedPrincipal (a w j:M)(v:signedValid a)(h:viewTag a w=O∨viewTag a w=lit 2∨viewTag a w=lit 5):
    PALogic.Spec.PA.Signed.principalM a w=PALogic.Spec.PA.Signed.principalM a j:=by
  have nz:viewTag a w≠Z:=by
    rcases h with t|t|t <;> rw [t] <;> first | exact nonzeroLit 1 (by decide) | exact nonzeroLit 2 (by decide) | exact nonzeroLit 5 (by decide)
  exact fixedCase _ _ _ _ (principalCases a w v nz) h

theorem normalizedTags (m:SourceMacro)(s i:M)(h:Valid m.rawFamily s):
    tagM m.rawFamily s i=O∨tagM m.rawFamily s i=lit 2∨tagM m.rawFamily s i=lit 3∨tagM m.rawFamily s i=lit 4∨tagM m.rawFamily s i=lit 5:=by
  let f:=m.rawFamily
  rcases casesValid f s h with ⟨p,r,hp,hm,rfl⟩|⟨p,r,k,hp,hm,t,rfl⟩
  · rw [normalTag]
    rcases m.law.tags p i hp with t|t|t|t|t
    · rw [t,ite_eq_right (show (O:M)≠lit 8 from litNe 1 8 (by decide))];exact .inl rfl
    · rw [t,ite_eq_right (litNe 3 8 (by decide))];exact .inr (.inr (.inl rfl))
    · rw [t,ite_eq_right (litNe 4 8 (by decide))];exact .inr (.inr (.inr (.inl rfl)))
    · rw [t,ite_eq_right (litNe 5 8 (by decide))];exact .inr (.inr (.inr (.inr rfl)))
    · rw [t,ite_eq_left rfl];exact .inr (.inl rfl)
  · rw [pendingTag];exact .inr (.inl rfl)

theorem rawViewTagExact (f:RawFamily)(L:Law f M)(p i:M)(h:f.valid p):
    f.tagM p i=(if viewTag (f.principalM p) (f.witnessM p i)=lit 2 then lit 8 else viewTag (f.principalM p) (f.witnessM p i)):=by
  change F (f.ruleM p i)=_
  rw [(L.localRule p i h).2.1,RawFamily.viewTag];rfl

theorem normalViewTag (f:RawFamily)(L:Law f M)(p r i:M)(h:f.valid p):
    tagM f (normalM p r) i=viewTag (f.principalM p) (f.witnessM p i):=by
  rw [normalTag,rawViewTagExact f L p i h]
  by_cases t:viewTag (f.principalM p) (f.witnessM p i)=lit 2
  · rw [ite_eq_left t,ite_eq_left rfl,t]
  · rw [ite_eq_right t]
    by_cases e:viewTag (f.principalM p) (f.witnessM p i)=lit 8
    · have tags:=L.tags p i h
      have raw:f.tagM p i=lit 8:=by rw [rawViewTagExact f L p i h,ite_eq_right t,e]
      exact False.elim (litNe 2 8 (by decide) ((doubleTag f L p i h raw).symm.trans e))
    · rw [ite_eq_right e]

private theorem rawBranchExact (f:RawFamily)(L:Law f M)(p i:M)(h:f.valid p):
    G (G (G (f.ruleM p i)))=
      if viewTag (f.principalM p) (f.witnessM p i)=O then
        if i=Z then viewLeft (f.principalM p) (f.witnessM p i) else viewRight (f.principalM p) (f.witnessM p i)
      else viewLeft (f.principalM p) (f.witnessM p i):=by
  rw [(L.localRule p i h).2.1,RawFamily.viewBranch];rfl

theorem normalPrincipalField (f:RawFamily)(L:Law f M)(p r i:M)(h:f.valid p):
    rprincipal (ruleM f (normalM p r) i)=f.principalM p:=by
  unfold rprincipal
  rw [ruleNormal]
  by_cases a:f.tagM p i=lit 8
  · rw [ite_eq_left a,NormalizedIdentity.viewM,sndPair,fstPair]
  · rw [ite_eq_right a]
    by_cases b:f.tagM p i=lit 4∧i=Z
    · rw [ite_eq_left b,NormalizedIdentity.viewM,sndPair,fstPair]
    · rw [ite_eq_right b,rawPrincipal f L p i h]

private theorem normalShape (m:SourceMacro)(p r i q:M)(hp:m.rawFamily.valid p)(hm:m.rawFamily.marked p r)
    (endEq:Preproof.endM q=endM m.rawFamily (normalM p r)):ruleShape q i (ruleM m.rawFamily (normalM p r) i):=by
  let f:=m.rawFamily
  have h:Valid f (normalM p r):=normalValid f p r hp hm
  let a:=f.principalM p
  let w:=f.witnessM p i
  let t:=viewTag a w
  have va:signedValid a:=sourcePrincipalValid m p hp
  have ts:tagM f (normalM p r) i=t:=normalViewTag f m.law p r i hp
  have tf:rtag (ruleM f (normalM p r) i)=t:=ts
  have tags:t=O∨t=lit 2∨t=lit 3∨t=lit 4∨t=lit 5:=ts ▸ normalizedTags m _ _ h
  have n0:t≠Z:=by rcases tags with z|z|z|z|z <;> rw [z] <;> first | exact nonzeroLit 1 (by decide) | exact nonzeroLit 2 (by decide) | exact nonzeroLit 3 (by decide) | exact nonzeroLit 4 (by decide) | exact nonzeroLit 5 (by decide)
  have n6:t≠lit 6:=by rcases tags with z|z|z|z|z <;> rw [z] <;> first | exact litNe 1 6 (by decide) | exact litNe 2 6 (by decide) | exact litNe 3 6 (by decide) | exact litNe 4 6 (by decide) | exact litNe 5 6 (by decide)
  have n7:t≠lit 7:=by rcases tags with z|z|z|z|z <;> rw [z] <;> first | exact litNe 1 7 (by decide) | exact litNe 2 7 (by decide) | exact litNe 3 7 (by decide) | exact litNe 4 7 (by decide) | exact litNe 5 7 (by decide)
  have pf:rprincipal (ruleM f (normalM p r) i)=a:=normalPrincipalField f m.law p r i hp
  apply (tagLogicalShape _ _ _ (tf.symm ▸ n0) (tf.symm ▸ n6) (tf.symm ▸ n7)).mpr
  refine ⟨⟨pf.symm ▸ va,?_,?_⟩,?_⟩
  · rw [pf,endEq,endNormal];exact (memberAppend _ _ _).mpr (.inr (m.law.localRule p i hp).1)
  · rw [pf,tf,viewTagInvariant a Z w]
  rw [tf,pf]
  have raw:f.tagM p i=(if t=lit 2 then lit 8 else t):=rawViewTagExact f m.law p i hp
  have br:=rawBranchExact f m.law p i hp
  change G (G (G (f.ruleM p i)))=(if t=O then if i=Z then viewLeft a w else viewRight a w else viewLeft a w) at br
  rcases tags with z|z|z|z|z
  · rw [z,ite_eq_left rfl]
    rw [z,ite_eq_right (show (O:M)≠lit 2 from litNe 1 2 (by decide))] at raw
    have eq:=fixedPrincipal a w i va (.inl z)
    unfold rbranch
    rw [ruleNormal,raw,ite_eq_right (show (O:M)≠lit 8 from litNe 1 8 (by decide)),ite_eq_right (fun e=>litNe 1 4 (by decide) e.1),br,z,ite_eq_left rfl,branchOfExact]
    have tz:viewTag a i=O:=by rw [←viewTagInvariant a w i];exact z
    rw [tz,ite_eq_left rfl]
    unfold viewLeft viewRight;rw [eq]
  · rw [z,ite_eq_right (show (lit 2:M)≠O from litNe 2 1 (by decide)),ite_eq_left rfl]
    rw [z,ite_eq_left rfl] at raw
    have eq:=fixedPrincipal a w Z va (.inr (.inl z))
    unfold rbranch
    rw [ruleNormal,ite_eq_left raw,NormalizedIdentity.viewM,sndPair,sndPair,sndPair,br,z,ite_eq_right (show (lit 2:M)≠O from litNe 2 1 (by decide))]
    exact .inl (by unfold viewLeft;rw [eq])
  · rw [z,ite_eq_right (show (lit 3:M)≠O from litNe 3 1 (by decide)),ite_eq_right (litNe 3 2 (by decide)),ite_eq_left rfl]
    rw [z,ite_eq_right (litNe 3 2 (by decide))] at raw
    have wi:w=i:=m.law.allWitness p i hp raw
    refine ⟨universalWitness f m.law _ _ h (ts.trans z),?_⟩
    unfold rbranch
    rw [ruleNormal,raw,ite_eq_right (litNe 3 8 (by decide)),ite_eq_right (fun e=>litNe 3 4 (by decide) e.1),br,z,ite_eq_right (show (lit 3:M)≠O from litNe 3 1 (by decide)),wi]
  · rw [z,ite_eq_right (show (lit 4:M)≠O from litNe 4 1 (by decide)),ite_eq_right (litNe 4 2 (by decide)),ite_eq_right (litNe 4 3 (by decide)),ite_eq_left rfl]
    rw [z,ite_eq_right (litNe 4 2 (by decide))] at raw
    unfold rbranch rwitness
    rw [ruleNormal,raw,ite_eq_right (litNe 4 8 (by decide))]
    by_cases iz:i=Z
    · rw [ite_eq_left ⟨rfl,iz⟩,NormalizedIdentity.viewM,sndPair,sndPair,sndPair,fstPair,iz,condZ]
      rfl
    · rw [ite_eq_right (fun h=>iz h.2),rawWitness f m.law p i hp,br,z,ite_eq_right (show (lit 4:M)≠O from litNe 4 1 (by decide)),condNZ iz]
  · rw [z,ite_eq_right (show (lit 5:M)≠O from litNe 5 1 (by decide)),ite_eq_right (litNe 5 2 (by decide)),ite_eq_right (litNe 5 3 (by decide)),ite_eq_right (litNe 5 4 (by decide)),ite_eq_left rfl]
    rw [z,ite_eq_right (litNe 5 2 (by decide))] at raw
    have eq:=fixedPrincipal a w Z va (.inr (.inr z))
    unfold rbranch
    rw [ruleNormal,raw,ite_eq_right (litNe 5 8 (by decide)),ite_eq_right (fun e=>litNe 5 4 (by decide) e.1),br,z,ite_eq_right (show (lit 5:M)≠O from litNe 5 1 (by decide))]
    unfold viewLeft;rw [eq]

private theorem pendingShape (m:SourceMacro)(p r k i q:M)(hp:m.rawFamily.valid p)
    (t:m.rawFamily.tagM p k=lit 8)(endEq:Preproof.endM q=endM m.rawFamily (pendingM p r k)):
    ruleShape q i (ruleM m.rawFamily (pendingM p r k) i):=by
  let f:=m.rawFamily
  let a:=f.principalM p
  let w:=f.witnessM p k
  have va:=sourcePrincipalValid m p hp
  have tag:viewTag a w=lit 2:=doubleTag f m.law p k hp t
  have e:=fixedPrincipal a w Z va (.inr (.inl tag))
  rw [rulePending]
  let R:=NormalizedIdentity.viewM (lit 2) a O (viewRight a w)
  change ruleShape q i R
  have fs:rtag R=lit 2∧rprincipal R=a∧rwitness R=O∧rbranch R=viewRight a w:=by unfold R rtag rprincipal rwitness rbranch NormalizedIdentity.viewM;simp only [fstPair,sndPair,and_self]
  apply (tagLogicalShape _ _ _ (fs.1.symm ▸ nonzeroLit 2 (by decide)) (fs.1.symm ▸ litNe 2 6 (by decide)) (fs.1.symm ▸ litNe 2 7 (by decide))).mpr
  refine ⟨⟨fs.2.1.symm ▸ va,?_,?_⟩,?_⟩
  · rw [fs.2.1,endEq,endPending];exact memberTail _ _ _ (rawMember f m.law p r k hp)
  · rw [fs.2.1,fs.1,viewTagInvariant a Z w,tag]
  · rw [fs.1,fs.2.1,fs.2.2.2,ite_eq_right (show (lit 2:M)≠O from litNe 2 1 (by decide)),ite_eq_left rfl]
    exact .inr (by unfold viewRight;rw [e])

theorem macroRuleShape (m:SourceMacro)(s i q:M)(h:Valid m.rawFamily s)(endEq:Preproof.endM q=endM m.rawFamily s):
    ruleShape q i (ruleM m.rawFamily s i):=by
  rcases casesValid m.rawFamily s h with ⟨p,r,hp,hm,rfl⟩|⟨p,r,k,hp,hm,t,rfl⟩
  · exact normalShape m p r i q hp hm endEq
  · exact pendingShape m p r k i q hp t endEq
#print axioms macroRuleShape
end PALogic.Spec.PA.Signed.NormalizedMacro
