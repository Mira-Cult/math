import OrdinalAnalysisAdaptersPAClockReflection436.ResourceIdentityRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.ResourceIdentity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.NormalizedIdentity
open PALogic.Spec.PA.Signed.Preproof
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem kindCases (s i:M)(h:Valid s):nextKind s i=Z∨nextKind s i=O:=by
  rcases NormalizedIdentity.casesValid s h.1 with ⟨p,hp,rfl⟩|⟨p,j,hp,t,rfl⟩
  · rw [nextKindNormal];by_cases t:F (Identity.ruleM p i)=lit 4∧i=Z
    · exact .inr (ite_eq_left t)
    · exact .inl (ite_eq_right t)
  · exact .inl (nextKindPending p j i)

/-- The exact physical rule view and the resource-aware immediate premise,
including the added absence literal on positive universal instantiation. -/
theorem stepLocal (s i:M)(h:Valid s)(live:NormalizedIdentity.Live s i):
    let v:=ResourceIdentity.ruleM s i
    member (F (G v)) (NormalizedIdentity.endM s)∧
      (if F v=lit 3 then pairIntro (G (G (G v))) (absent (F (G (G v)))) (NormalizedIdentity.endM s) (nextEnd s i)
       else unaryIntro (G (G (G v))) (NormalizedIdentity.endM s) (nextEnd s i)) :=by
  rcases NormalizedIdentity.casesValid s h.1 with ⟨p,hp,rfl⟩|⟨p,j,hp,t,rfl⟩
  · have nz:F (Identity.ruleM p i)≠Z:=(NormalizedIdentity.liveNormal p i).mp live
    rcases kindCases _ _ h with k|k
    · have no:nextKind (normalM p) i≠O:=by rw [k];exact fun e=>Equations.nz _ e.symm
      have loc:=normalIdentityLocal p i h live k
      dsimp only
      rw [ruleExact,ite_eq_right no,NormalizedIdentity.ruleNormal,nextEndExact,ite_eq_right no]
      simp only [viewM,fstPair,sndPair]
      exact loc
    · have loc:=resourceNormalEnd p i h k
      have old:=NormalizedIdentity.normalLocal p i hp nz
      dsimp only
      rw [ruleExact,ite_eq_left k,(normalFields p).2.1,nextEndExact,ite_eq_left k]
      simp only [viewM,fstPair,sndPair,ite_eq_right (litNe 4 3 (by decide))]
      exact ⟨old.1,loc.2⟩
  · have k:=nextKindPending p j i
    have no:nextKind (pendingM p j) i≠O:=by rw [k];exact fun e=>Equations.nz _ e.symm
    dsimp only
    rw [ruleExact,ite_eq_right no,NormalizedIdentity.rulePending,nextEndExact,ite_eq_right no,nextPayloadPending]
    simp only [viewM,fstPair,sndPair,ite_eq_right (litNe 2 3 (by decide))]
    exact pendingLocal p j i hp t

#print axioms stepLocal
end PALogic.Spec.PA.Signed.ResourceIdentity
