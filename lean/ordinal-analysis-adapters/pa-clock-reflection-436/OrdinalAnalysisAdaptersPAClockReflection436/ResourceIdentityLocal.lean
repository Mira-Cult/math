import OrdinalAnalysisAdaptersPAClockReflection436.ResourceIdentityValidity
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.ResourceIdentity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.NormalizedIdentity
open PALogic.Spec.PA.Signed.Preproof
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open Aperture.PRA.Packed.BoundedGuard Aperture.Code.BoundedReceiptGuard
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem resourceRankExact : (resourceRank:M)=rank Z (lit 2):=by
  change Identity.finiteOrdinal (lit 2:M)=rank Z (lit 2);rw [Identity.finiteOrdinalExact,rankZero]
theorem resourceRankValid :validM (resourceRank:M)=O:=by rw [resourceRankExact];exact SmallRank.rankValid _ _
theorem resourceRankLarge :lessM (consN (Z:M) Z) resourceRank=O:=by
  have q:lessM (Identity.finiteOrdinal (S Z:M)) (resourceRank:M)=O:=Identity.finiteOrdinalStrict _ _ (leR _)
  rw [Identity.finiteOrdinalExact,copiesSucc,copiesZero] at q;exact q

theorem resourceLeafNode (n:M):resourceLeaf n=Preproof.nodeM (lit 1) (consN (included n) (consN (absent n) Z)) resourceRank Z Z n Z Z Z:=by
  unfold resourceLeaf at3 Preproof.resourceAxPR
  simp only [Preproof.nodeExact,constE,chooseE,Equations.proj,Equations.zero,condZ,Preproof.pairWord,incE,pairE,memberPR,absentPR]
  have v0:push n (push resourceRank (push (Z:M) Fin.elim0)) 0=n:=rfl
  have v1:push n (push resourceRank (push (Z:M) Fin.elim0)) 1=resourceRank:=rfl
  have v2:push n (push resourceRank (push (Z:M) Fin.elim0)) 2=Z:=rfl
  rw [v0,v1,v2,condZ];rfl

theorem resourceLeafFields (n:M):at1 Preproof.tag (resourceLeaf n)=lit 1∧Preproof.endM (resourceLeaf n)=consN (included n) (consN (absent n) Z)∧
    Preproof.ordM (resourceLeaf n)=resourceRank∧Preproof.cutM (resourceLeaf n)=Z∧Preproof.accM (resourceLeaf n)=Z∧
    at1 Preproof.dataP (resourceLeaf n)=n∧at1 Preproof.auxP (resourceLeaf n)=Z∧at1 Preproof.leftP (resourceLeaf n)=Z∧at1 Preproof.rightP (resourceLeaf n)=Z:=by
  rw [resourceLeafNode];exact Preproof.nodeFields ..

/-- A resource terminal is the literal original Preproof node admitted by
the old metadata checker, without any compiled source leaf hypothesis. -/
theorem resourceLeafAccepted (n:M):Preproof.metadataAccept (resourceLeaf n):=by
  let p:=resourceLeaf n
  have fields:=resourceLeafFields n
  obtain ⟨tag,ends,ord,cut,acc,dat,aux,l,r⟩:=fields
  apply (metadataLocal p).mpr
  simp only [metadataGuard,holdsM,oneBit]
  simp only [at1,oneE,constE,Equations.zero]
  change at1 validCode (Preproof.ordM p)=O∧(Preproof.accM p=Z∨Preproof.accM p=O)∧_
  refine ⟨by rw [ord];exact resourceRankValid,.inl acc,.inr (.inl ?_)⟩
  simp only [resourceAxG,holdsM,eqSelf,oneBit]
  unfold at1
  simp only [constE,oneE,incE,pairE,Equations.proj,Equations.zero,Aperture.PRA.Packed.Parametric.threeEActual]
  change at1 Preproof.tag p=lit 1∧validM (Preproof.ordM p)=O∧consN Z Z<ₚ(Preproof.ordM p)∧(at1 auxP p=Z∨at1 auxP p=O)∧at3 resourceAxPR (at1 dataP p) (Preproof.ordM p) (at1 auxP p)=p
  rw [tag,ord,aux,dat]
  refine ⟨rfl,resourceRankValid,?_,.inl rfl,rfl⟩
  have h:=resourceRankLarge (M:=M)
  have one:consN (Z:M) Z=O:=by unfold consN pairN;simp only [addZ,triZ];rfl
  have no:resourceRank≠(Z:M):=by intro e;rw [e,lessZeroRight] at h;exact Equations.nz _ h.symm
  have no1:resourceRank≠(O:M):=by intro e;rw [e,one,lessIrreflexive] at h;exact Equations.nz _ h.symm
  rw [one]
  rcases casesZS (resourceRank:M) with z|⟨a,z⟩
  · exact False.elim (no z)
  · rcases casesZS a with k|⟨b,k⟩
    · exact False.elim (no1 (by rw [z,k];rfl))
    · rw [z,k];exact leSucc (leSucc (leZ _))

private theorem posPhaseOfUniversal (p i:M)(hp:Identity.identityAdmitted p)(tag:F (Identity.ruleM p i)=lit 3):Identity.phM p=Z:=by
  have old:=(Identity.identityAdmittedExact _).mp hp
  rcases old.2.2.2.1 with z|o
  · exact z
  · have pen:=old.2.2.2.2 o
    have tags:=principalNegTags (Identity.formM p) (Identity.replyM p) pen.1
    rw [←Identity.ruleAtOne p i o] at tags
    rcases tags with a|a|a <;> rw [tag] at a <;> first | exact False.elim (litNe 3 1 (by decide) a) | exact False.elim (litNe 3 4 (by decide) a) | exact False.elim (litNe 3 5 (by decide) a)
private theorem negPhaseOfExists (p i:M)(hp:Identity.identityAdmitted p)(tag:F (Identity.ruleM p i)=lit 4):Identity.phM p=O∧F (Identity.formM p)=lit 5:=by
  have old:=(Identity.identityAdmittedExact _).mp hp
  rcases old.2.2.2.1 with z|o
  · have h:F (principalM (rawPos (Identity.formM p)) i)≠Z:=by rw [←Identity.ruleAtZero p i z,tag];exact Equations.nz _
    have tags:=principalPosTags _ _ h
    rw [←Identity.ruleAtZero p i z] at tags
    rcases tags with a|a|a <;> rw [tag] at a <;> first | exact False.elim (litNe 4 2 (by decide) a) | exact False.elim (litNe 4 3 (by decide) a) | exact False.elim (litNe 4 5 (by decide) a)
  · refine ⟨o,?_⟩
    have pen:=old.2.2.2.2 o
    rcases principalPosShape (Identity.formM p) (Identity.replyM p) pen.1 with h3|h4|h5
    · have eq:pairN (lit 3) (pairN (F (G (Identity.formM p))) (G (G (Identity.formM p))))=Identity.formM p:=by rw [decodePair,←h3,decodePair]
      have rr:=Identity.ruleAtOne p i o
      nth_rewrite 1 [←eq] at rr
      rw [principalImpNeg] at rr
      have r:=congrArg F rr;rw [tag,pv,fstPair] at r;exact False.elim (litNe 4 1 (by decide) r)
    · have eq:pairN (lit 4) (G (Identity.formM p))=Identity.formM p:=by rw [←h4,decodePair]
      have rr:=Identity.ruleAtOne p i o
      nth_rewrite 1 [←eq] at rr
      rw [principalNegNeg] at rr
      have r:=congrArg F rr;rw [tag,pv,fstPair] at r;exact False.elim (litNe 4 5 (by decide) r)
    · exact h5

theorem resourceNormalEnd (p i:M)(h:Valid (normalM p))(kind:nextKind (normalM p) i=O):
    Preproof.metadataAccept (nextPayload (normalM p) i)∧
    unaryIntro (included (Identity.branchWitness p i)) (NormalizedIdentity.endM (normalM p)) (Preproof.endM (nextPayload (normalM p) i)):=by
  have old:=h.1
  have hp:Identity.identityAdmitted p:=by
    rcases old with ⟨_,hp⟩|⟨o,_,_⟩
    · rwa [(normalFields p).2.1] at hp
    · rw [(normalFields p).1] at o;exact False.elim (Equations.nz _ o.symm)
  have k:=kind
  rw [nextKindNormal] at k
  have tag:F (Identity.ruleM p i)=lit 4∧i=Z:=by by_contra q;rw [ite_eq_right q] at k;exact Equations.nz _ k.symm
  obtain ⟨ph,form⟩:=negPhaseOfExists p i hp tag.1
  have wit:Identity.branchWitness p i=Identity.replyM p:=by rw [Identity.branchWitnessExact,ph,ite_eq_right (show (O:M)≠Z from Equations.nz _)]
  have mk:=h.2
  rw [(normalFields p).2.1] at mk
  have mem:=mk ph form
  rw [nextPayloadNormal,kind,ite_eq_left rfl,NormalizedIdentity.endNormal,(resourceLeafFields _).2.1]
  refine ⟨resourceLeafAccepted _,?_⟩
  intro a ha
  rw [memberCons,memberCons] at ha
  rcases ha with e|e|e
  · rw [←e];exact memberHead _ _
  · rw [←e,wit];exact memberTail _ _ _ mem
  · rw [memberExact,deleteZero] at e;exact False.elim (e rfl)

/-- Positive universal introduces both the actual matrix and its negative
membership marker. All other normalized identity children retain the
original unary premise interface. -/
theorem normalIdentityLocal (p i:M)(h:Valid (normalM p))(live:Live (normalM p) i)(kind:nextKind (normalM p) i=Z):
    member (Identity.selectedPrincipal p) (NormalizedIdentity.endM (normalM p))∧
    (if F (Identity.ruleM p i)=lit 3 then pairIntro (at2 Identity.selectBranchPR p i) (absent (Identity.branchWitness p i)) (NormalizedIdentity.endM (normalM p)) (NormalizedIdentity.endM (nextPayload (normalM p) i))
     else unaryIntro (at2 Identity.selectBranchPR p i) (NormalizedIdentity.endM (normalM p)) (NormalizedIdentity.endM (nextPayload (normalM p) i))):=by
  have hp:Identity.identityAdmitted p:=by
    rcases h.1 with ⟨_,hp⟩|⟨o,_,_⟩
    · rwa [(normalFields p).2.1] at hp
    · rw [(normalFields p).1] at o;exact False.elim (Equations.nz _ o.symm)
  have nz: F (Identity.ruleM p i)≠Z:=(liveNormal p i).mp live
  have old:=NormalizedIdentity.normalLocal p i hp nz
  refine ⟨old.1,?_⟩
  rw [nextPayloadNormal,kind,ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm)]
  by_cases tag:F (Identity.ruleM p i)=lit 3
  · rw [ite_eq_left tag,ite_eq_left tag,NormalizedIdentity.endNormal,NormalizedIdentity.endNormal,(addMarkerFields _ _).2.2.1]
    have ph:=posPhaseOfUniversal p i hp tag
    rw [Identity.branchWitnessExact,ph,ite_eq_left rfl]
    have loc:=Identity.localIdentityRule p i hp nz
    rw [loc.2.2.2,ite_eq_right (by rw [tag];exact litNe 3 2 (by decide))]
    intro a ha
    rw [memberCons,memberCons] at ha
    rcases ha with e|e|e
    · rw [←e];exact memberTail _ _ _ (memberHead _ _)
    · rw [←e];exact memberHead _ _
    · exact memberTail _ _ _ (memberTail _ _ _ e)
  · rw [ite_eq_right tag,ite_eq_right tag];exact old.2

#print axioms resourceLeafAccepted
#print axioms resourceNormalEnd
#print axioms normalIdentityLocal
end PALogic.Spec.PA.Signed.ResourceIdentity
