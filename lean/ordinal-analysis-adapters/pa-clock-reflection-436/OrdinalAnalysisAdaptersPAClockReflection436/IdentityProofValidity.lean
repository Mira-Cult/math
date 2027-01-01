import OrdinalAnalysisAdaptersPAClockReflection436.IdentityProofCode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Identity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def positiveView (p:M):M:=principalM (rawPos (formM p)) (replyM p)
def positivePending (p:M):Prop:=
    F (positiveView p)≠Z∧member (F (G (positiveView p))) (seqM p)∧
      (F (positiveView p)=lit 2→member (G (G (positiveView p))) (seqM p))
def validIdentity (p:M):Prop:=
    at1 formHeightPR (formM p)≠Z∧member (rawPos (formM p)) (seqM p)∧
    member (rawNeg (formM p)) (seqM p)∧(phM p=Z∨phM p=O)∧
    (phM p=O→positivePending p)

theorem startValid (a w:M)(ha:at1 formHeightPR a≠Z):validIdentity (at2 startPR a w) := by
  rw [startExact]
  obtain ⟨t,f,s,r⟩:=nodeFields (Z:M) a (consN (rawPos a) (consN (rawNeg a) w)) Z
  unfold validIdentity
  rw [f,s,t]
  exact ⟨ha,memberHead _ _,memberTail _ _ _ (memberHead _ _),.inl rfl,fun e=>False.elim (Equations.nz _ e.symm)⟩

private theorem nextPhaseZero (p i:M)(hp:phM p=Z)(nz:F (ruleM p i)≠Z):
    let r:=ruleM p i
    nextM p i=nodeM O (formM p) (consN (F (G r)) (if F r=lit 2 then consN (G (G r)) (seqM p) else seqM p)) i := by
  rw [nextExact,ite_eq_right nz,ite_eq_left hp]
private theorem nextPhaseOne (p i:M)(hp:phM p=O)(nz:F (ruleM p i)≠Z):
    nextM p i=nodeM Z (G (at2 selectBranchPR p i)) (consN (at2 selectBranchPR p i) (seqM p)) Z := by
  rw [nextExact,ite_eq_right nz,hp,ite_eq_right (show (O:M)≠Z from Equations.nz _),selectBranchExact]

theorem phaseZeroPreserve (p i:M)(h:validIdentity p)(hp:phM p=Z)(nz:F (ruleM p i)≠Z):
    validIdentity (nextM p i)∧countM (nextM p i)<ₚcountM p := by
  let r:=ruleM p i
  let w:=consN (F (G r)) (if F r=lit 2 then consN (G (G r)) (seqM p) else seqM p)
  let q:=nextM p i
  have eq:q=nodeM O (formM p) w i:=nextPhaseZero p i hp nz
  obtain ⟨t,f,s,k⟩:=nodeFields (O:M) (formM p) w i
  rw [←eq] at t f s k
  have keep (a:M)(m:member a (seqM p)):member a w := by
    unfold w
    apply memberTail
    by_cases e:F r=lit 2
    · rw [ite_eq_left e];exact memberTail _ _ _ m
    · rw [ite_eq_right e];exact m
  have pos:positiveView q=r:=by unfold positiveView;rw [f,k];change _=ruleM p i;rw [ruleAtZero p i hp]
  refine ⟨?_,countPhaseZeroToOne p q hp t f.symm⟩
  unfold validIdentity
  rw [f,s,t]
  refine ⟨h.1,keep _ h.2.1,keep _ h.2.2.1,.inr rfl,?_⟩
  intro _
  unfold positivePending
  rw [pos,s]
  refine ⟨nz,memberHead _ _,?_⟩
  intro e
  unfold w
  rw [ite_eq_left e]
  exact memberTail _ _ _ (memberHead _ _)

private theorem phaseOneChild (p i a c:M)(hp:phM p=O)(nz:F (ruleM p i)≠Z)
    (hc:at2 selectBranchPR p i=c)
    (side:(c=rawPos a∧member (rawNeg a) (seqM p))∨(c=rawNeg a∧member (rawPos a) (seqM p)))
    (ha:at1 formHeightPR a≠Z)(rk:at1 logicalSizePR a<ₚat1 logicalSizePR (formM p)):
    validIdentity (nextM p i)∧countM (nextM p i)<ₚcountM p := by
  have raw:G c=a:=by
    rcases side with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> exact sndPair _ _
  let q:=nextM p i
  have eq:q=nodeM Z a (consN c (seqM p)) Z:=by change nextM p i=_;rw [nextPhaseOne p i hp nz,hc,raw]
  obtain ⟨t,f,s,r⟩:=nodeFields (Z:M) a (consN c (seqM p)) Z
  rw [←eq] at t f s r
  refine ⟨?_,countPhaseOneToZero p q hp t (by rw [f];exact rk)⟩
  unfold validIdentity
  rw [t,f,s]
  refine ⟨ha,?_,?_,.inl rfl,fun e=>False.elim (Equations.nz _ e.symm)⟩
  · rcases side with ⟨e,_⟩|⟨e,m⟩
    · rw [e];exact memberHead _ _
    · exact memberTail _ _ _ m
  · rcases side with ⟨e,m⟩|⟨e,_⟩
    · exact memberTail _ _ _ m
    · rw [e];exact memberHead _ _

theorem phaseOnePreserve (p i:M)(h:validIdentity p)(hp:phM p=O):
    F (ruleM p i)≠Z∧validIdentity (nextM p i)∧countM (nextM p i)<ₚcountM p := by
  have pen:=h.2.2.2.2 hp
  let a:=formM p
  let A:=F (G a)
  let B:=G (G a)
  have eq:pairN (F a) (pairN A B)=a:=by unfold A B;rw [decodePair,decodePair]
  have posnz:F (principalM (rawPos a) (replyM p))≠Z:=pen.1
  have formvalid:at1 formHeightPR a≠Z:=h.1
  rcases principalPosShape a (replyM p) posnz with imp|neg|all
  · have ea:pairN (lit 3) (pairN A B)=a:=by rw [←imp,eq]
    have pv:positiveView p=Signed.pv 2 (rawNeg A) (rawPos B):=by
      unfold positiveView
      change principalM (rawPos a) (replyM p)=_
      rw [←ea,principalImpPos]
    have rv:ruleM p i=Signed.pv 1 (rawPos A) (rawNeg B):=by
      rw [ruleAtOne p i hp];change principalM (rawNeg a) (replyM p)=_;rw [←ea,principalImpNeg]
    have nz:F (ruleM p i)≠Z:=by rw [rv,Signed.pv,fstPair];exact Equations.nz _
    have left:member (rawNeg A) (seqM p):=by
      have z:=pen.2.1;rw [pv,Signed.pv,sndPair,fstPair] at z;exact z
    have right:member (rawPos B) (seqM p):=by
      have z:=pen.2.2;rw [pv,Signed.pv,fstPair,sndPair,sndPair] at z;exact z rfl
    have ranks:=impBranchValidRank A B (ea.symm ▸ formvalid)
    refine ⟨nz,?_⟩
    by_cases z:i=Z
    · have sel:at2 selectBranchPR p i=rawPos A:=by
        rw [selectBranchExact,rv,Signed.pv,fstPair,sndPair,fstPair,sndPair,ite_eq_left (show (lit 1:M)=O from rfl),ite_eq_left z]
      exact phaseOneChild p i A _ hp nz sel (.inl ⟨rfl,left⟩) ranks.1 (by change at1 logicalSizePR A<ₚat1 logicalSizePR a;rw [←ea];exact ranks.2.2.1)
    · have sel:at2 selectBranchPR p i=rawNeg B:=by
        rw [selectBranchExact,rv,Signed.pv,fstPair,sndPair,fstPair,sndPair,ite_eq_left (show (lit 1:M)=O from rfl),ite_eq_right z]
      exact phaseOneChild p i B _ hp nz sel (.inr ⟨rfl,right⟩) ranks.2.1 (by change at1 logicalSizePR B<ₚat1 logicalSizePR a;rw [←ea];exact ranks.2.2.2)
  · let b:=G a
    have ea:pairN (lit 4) b=a:=by rw [←neg];exact decodePair _
    have pv:positiveView p=Signed.pv 5 (rawNeg b) Z:=by
      unfold positiveView;change principalM (rawPos a) (replyM p)=_;rw [←ea,principalNegPos]
    have rv:ruleM p i=Signed.pv 5 (rawPos b) Z:=by
      rw [ruleAtOne p i hp];change principalM (rawNeg a) (replyM p)=_;rw [←ea,principalNegNeg]
    have nz:F (ruleM p i)≠Z:=by rw [rv,Signed.pv,fstPair];exact Equations.nz _
    have mem:member (rawNeg b) (seqM p):=by
      have z:=pen.2.1;rw [pv,Signed.pv,sndPair,fstPair] at z;exact z
    have sel:at2 selectBranchPR p i=rawPos b:=by
      rw [selectBranchExact,rv,Signed.pv,fstPair,sndPair,fstPair,sndPair,ite_eq_right (fun e=>by have z:=litInjective 5 1 e;contradiction)]
    have rk:=negBranchValidRank b (ea.symm ▸ formvalid)
    exact ⟨nz,phaseOneChild p i b _ hp nz sel (.inl ⟨rfl,mem⟩) rk.1 (by change at1 logicalSizePR b<ₚat1 logicalSizePR a;rw [←ea];exact rk.2)⟩
  · have ea:pairN (lit 5) (pairN A B)=a:=by rw [←all,eq]
    let b:=instRaw A B (replyM p)
    have pv:positiveView p=Signed.pv 3 (rawPos b) Z:=by
      unfold positiveView;change principalM (rawPos a) (replyM p)=_;rw [←ea,principalAllPos]
    have rv:ruleM p i=Signed.pv 4 (rawNeg b) Z:=by
      rw [ruleAtOne p i hp];change principalM (rawNeg a) (replyM p)=_;rw [←ea,principalAllNeg]
    have nz:F (ruleM p i)≠Z:=by rw [rv,Signed.pv,fstPair];exact Equations.nz _
    have mem:member (rawPos b) (seqM p):=by
      have z:=pen.2.1;rw [pv,Signed.pv,sndPair,fstPair] at z;exact z
    have sel:at2 selectBranchPR p i=rawNeg b:=by
      rw [selectBranchExact,rv,Signed.pv,fstPair,sndPair,fstPair,sndPair,ite_eq_right (fun e=>by have z:=litInjective 4 1 e;contradiction)]
    have rk:=allBranchValidRank A B (replyM p) (ea.symm ▸ formvalid)
    exact ⟨nz,phaseOneChild p i b _ hp nz sel (.inr ⟨rfl,mem⟩) rk.1 (by change at1 logicalSizePR b<ₚat1 logicalSizePR a;rw [←ea];exact rk.2)⟩

theorem identityStepPreserve (p i:M)(h:validIdentity p)(nz:F (ruleM p i)≠Z):
    validIdentity (nextM p i)∧countM (nextM p i)<ₚcountM p := by
  rcases h.2.2.2.1 with z|o
  · exact phaseZeroPreserve p i h z nz
  · exact (phaseOnePreserve p i h o).2
#print axioms startValid
#print axioms identityStepPreserve
end PALogic.Spec.PA.Signed.Identity
