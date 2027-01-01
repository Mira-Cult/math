import OrdinalAnalysisAdaptersPAClockReflection436.ResourceIdentitySiblings
import OrdinalAnalysisAdaptersPAClockReflection436.ResourceMembers
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.ResourceIdentity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.NormalizedIdentity PALogic.Spec.PA.Signed.Preproof
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

/-- No new unbounded numerical index is invented by the negative-universal
identity branch: the stored witness is already in an explicit absence
literal of the actual parent sequent. -/
theorem existentialWitnessMember (s i:M)(h:Valid s)(tag:F (ResourceIdentity.ruleM s i)=lit 4):
    member (absent (F (G (G (ResourceIdentity.ruleM s i))))) (NormalizedIdentity.endM s):=by
  rcases NormalizedIdentity.casesValid s h.1 with ⟨p,hp,rfl⟩|⟨p,j,hp,t,rfl⟩
  · have t:=tag
    rw [ruleTagNormal] at t
    have old:=(Identity.identityAdmittedExact _).mp hp
    have ph:Identity.phM p=O:=by
      rcases old.2.2.2.1 with z|o
      · have nz:F (Identity.ruleM p i)≠Z:=by rw [t];exact Equations.nz _
        rw [Identity.ruleAtZero _ _ z] at nz t
        have ts:=principalPosTags _ _ nz
        rw [t] at ts
        rcases ts with y|y|y <;>
          first | exact False.elim (litNe 4 2 (by decide) y) | exact False.elim (litNe 4 3 (by decide) y) | exact False.elim (litNe 4 5 (by decide) y)
      · exact o
    have same:Identity.branchWitness p i=Identity.branchWitness p Z:=by
      rw [Identity.branchWitnessExact,Identity.branchWitnessExact,ph,ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_right (show (O:M)≠Z from Equations.nz _)]
    have t0:F (Identity.ruleM p Z)=lit 4:=by rw [Identity.ruleAtOne _ _ ph,←Identity.ruleAtOne p i ph];exact t
    have k:nextKind (normalM p) Z=O:=by rw [nextKindNormal,ite_eq_left ⟨t0,rfl⟩]
    have loc:=(resourceNormalEnd p Z h k).2
    rw [nextPayloadNormal,k,ite_eq_left rfl,(resourceLeafFields _).2.1] at loc
    have mem:member (absent (Identity.branchWitness p Z)) (consN (included (Identity.branchWitness p Z)) (NormalizedIdentity.endM (normalM p))):=
      loc _ (memberTail _ _ _ (memberHead _ _))
    rw [memberCons] at mem
    have m:=mem.resolve_left (fun e=>litNe 2 3 (by decide) (by have f:=congrArg F e;simpa [included,absent,fstPair] using f))
    have wit:F (G (G (ResourceIdentity.ruleM (normalM p) i)))=Identity.branchWitness p i:=by
      rw [ruleExact]
      by_cases q:nextKind (normalM p) i=O
      · rw [ite_eq_left q,(normalFields p).2.1,viewM,sndPair,sndPair,fstPair]
      · rw [ite_eq_right q,NormalizedIdentity.ruleNormal,viewM,sndPair,sndPair,fstPair]
    rw [wit,same];exact m
  · rw [ruleTagPending] at tag;exact False.elim (litNe 2 4 (by decide) tag)

theorem existentialWitnessBound (s i:M)(h:Valid s)(tag:F (ResourceIdentity.ruleM s i)=lit 4):
    F (G (G (ResourceIdentity.ruleM s i)))≤ₚresourceBound (NormalizedIdentity.endM s):=
  resourceMemberBound _ _ (existentialWitnessMember s i h tag)

theorem universalWitnessExact (s i:M)(h:Valid s)(tag:F (ResourceIdentity.ruleM s i)=lit 3):
    F (G (G (ResourceIdentity.ruleM s i)))=i:=by
  rcases NormalizedIdentity.casesValid s h.1 with ⟨p,hp,rfl⟩|⟨p,j,hp,t,rfl⟩
  · have rt:=tag
    rw [ruleTagNormal] at rt
    have old:=(Identity.identityAdmittedExact _).mp hp
    have ph:Identity.phM p=Z:=by
      rcases old.2.2.2.1 with z|o
      · exact z
      · have pen:=old.2.2.2.2 o
        have tags:=principalNegTags (Identity.formM p) (Identity.replyM p) pen.1
        rw [←Identity.ruleAtOne p i o,rt] at tags
        rcases tags with a|a|a <;> first | exact False.elim (litNe 3 1 (by decide) a) | exact False.elim (litNe 3 4 (by decide) a) | exact False.elim (litNe 3 5 (by decide) a)
    have no:nextKind (normalM p) i≠O:=by
      rw [nextKindNormal,ite_eq_right (fun a=>litNe 3 4 (by decide) (rt.symm.trans a.1))]
      exact fun e=>Equations.nz _ e.symm
    rw [ruleExact,ite_eq_right no,NormalizedIdentity.ruleNormal,viewM,sndPair,sndPair,fstPair,Identity.branchWitnessExact,ph,ite_eq_left rfl]
  · rw [ruleTagPending] at tag;exact False.elim (litNe 2 3 (by decide) tag)

#print axioms existentialWitnessBound
#print axioms universalWitnessExact
end PALogic.Spec.PA.Signed.ResourceIdentity
