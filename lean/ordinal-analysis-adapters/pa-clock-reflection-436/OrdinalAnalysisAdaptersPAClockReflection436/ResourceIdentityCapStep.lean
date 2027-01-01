import OrdinalAnalysisAdaptersPAClockReflection436.ResourceIdentityCap
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.ResourceIdentity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.NormalizedIdentity PALogic.Spec.PA.Signed.Preproof
open Aperture.PRA.LiteralDiagonal.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

private theorem nextSaved (p i n:M)(nz:F (Identity.ruleM p i)≠Z)(hi:i≤ₚn):
    Identity.replyM (Identity.nextM p i)≤ₚn:=by
  rw [Identity.nextExact,ite_eq_right nz]
  by_cases ph:Identity.phM p=Z
  · rw [ite_eq_left ph,(Identity.nodeFields _ _ _ _).2.2.2];exact hi
  · rw [ite_eq_right ph,(Identity.nodeFields _ _ _ _).2.2.2];exact leZ _

/-- The actual normalized child preserves the whole carried cap, including
both saved reply slots, not just the currently displayed sequent. -/
theorem identityChildCap (s i n:M)(h:Valid s)(live:NormalizedIdentity.Live s i)
    (kind:nextKind s i=Z)(hc:cap s≤ₚn)(hi:i≤ₚn):cap (nextPayload s i)≤ₚn:=by
  have b:=(capBounds s n).mp hc
  have ends:=nextEndCap s i n h live hc hi
  rw [nextEndExact,kind,ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm)] at ends
  apply (capBounds _ _).mpr
  refine ⟨ends,?_⟩
  rcases NormalizedIdentity.casesValid s h.1 with ⟨p,hp,rfl⟩|⟨p,j,hp,t,rfl⟩
  · have nz:F (Identity.ruleM p i)≠Z:=(liveNormal p i).mp live
    rw [nextPayloadNormal,kind,ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm)]
    by_cases t:F (Identity.ruleM p i)=lit 3
    · rw [ite_eq_left t,(normalFields _).2.1,(normalFields _).2.2,(addMarkerFields _ _).2.2.2]
      exact ⟨nextSaved _ _ _ nz hi,leZ _⟩
    · rw [ite_eq_right t,nextNormal]
      by_cases d:F (Identity.ruleM p i)=lit 2
      · rw [ite_eq_left d,(pendingFields _ _).2.1,(pendingFields _ _).2.2]
        rw [(normalFields p).2.1] at b
        exact ⟨b.2.1,hi⟩
      · rw [ite_eq_right d,(normalFields _).2.1,(normalFields _).2.2]
        exact ⟨nextSaved _ _ _ nz hi,leZ _⟩
  · rw [nextPayloadPending,nextPending,(normalFields _).2.1,(normalFields _).2.2]
    rw [(pendingFields _ _).2.2] at b
    exact ⟨nextSaved _ _ _ (by rw [t];exact Equations.nz _) b.2.2,leZ _⟩

/-- The other selected payload is the real resource axiom; its literal
index (the hidden core cap) is bounded in addition to its end. -/
theorem resourceChildCap (s i n:M)(h:Valid s)(live:NormalizedIdentity.Live s i)
    (kind:nextKind s i=O)(hc:cap s≤ₚn)(hi:i≤ₚn):
    resourceBound (Preproof.endM (nextPayload s i))≤ₚn ∧ at1 Preproof.dataP (nextPayload s i)≤ₚn:=by
  have e:=nextEndCap s i n h live hc hi
  rw [nextEndExact,ite_eq_left kind] at e
  refine ⟨e,?_⟩
  rcases NormalizedIdentity.casesValid s h.1 with ⟨p,hp,rfl⟩|⟨p,j,hp,t,rfl⟩
  · rw [nextPayloadNormal,ite_eq_left kind,(resourceLeafFields _).2.2.2.2.2.1]
    have w:=witnessCap (normalM p) i n h hc hi
    rw [ruleExact,ite_eq_left kind,(normalFields p).2.1,viewM,sndPair,sndPair,fstPair] at w
    exact w
  · rw [nextKindPending] at kind;exact False.elim (Equations.nz _ kind.symm)

/-- The genuine initial identity leaf has both saved indices zero and
only adds a positive/negative ordinary formula, not a resource marker. -/
theorem startCap (a w:M):cap (normalM (at2 Identity.startPR a w))=resourceBound w:=by
  rw [capExact,NormalizedIdentity.endNormal,(normalFields _).2.1,(normalFields _).2.2,Identity.startExact]
  rw [(Identity.nodeFields _ _ _ _).2.2.1,(Identity.nodeFields _ _ _ _).2.2.2]
  rw [resourceCons,rawPos,fstPair,ite_eq_right (show (Z:M)≠lit 3 from fun e=> (by decide : (0:Nat)≠3) (litInjective _ _ e))]
  rw [resourceCons,rawNeg,fstPair,ite_eq_right (show (O:M)≠lit 3 from fun e=> (by decide : (1:Nat)≠3) (litInjective _ _ e))]
  rw [maxRight _ _ (leR _)]
  exact maxLeft _ _ (leZ _)

#print axioms identityChildCap
#print axioms resourceChildCap
#print axioms startCap
end PALogic.Spec.PA.Signed.ResourceIdentity
