import OrdinalAnalysisAdaptersPAClockReflection436.ResourceIdentityEqual
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.ResourceIdentity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.NormalizedIdentity
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem ruleTagNormal (p i:M):F (ResourceIdentity.ruleM (normalM p) i)=F (Identity.ruleM p i):=by
  rw [ruleExact]
  by_cases h:nextKind (normalM p) i=O
  · rw [ite_eq_left h,viewM,fstPair,nextKindNormal] at *
    by_cases t:F (Identity.ruleM p i)=lit 4∧i=Z
    · exact t.1.symm
    · rw [ite_eq_right t] at h;exact False.elim (Equations.nz _ h.symm)
  · rw [ite_eq_right h,NormalizedIdentity.ruleNormal,viewM,fstPair]

theorem ruleTagPending (p i j:M):F (ResourceIdentity.ruleM (pendingM p i) j)=lit 2:=by
  rw [ruleExact,nextKindPending,ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm),NormalizedIdentity.rulePending,viewM,fstPair]

theorem binaryTagStable (s i j:M)(h:Valid s)(t:F (ResourceIdentity.ruleM s i)=lit 1∨F (ResourceIdentity.ruleM s i)=lit 4):
    F (ResourceIdentity.ruleM s j)=F (ResourceIdentity.ruleM s i):=by
  rcases NormalizedIdentity.casesValid s h.1 with ⟨p,hp,rfl⟩|⟨p,k,hp,r,rfl⟩
  · rw [ruleTagNormal,ruleTagNormal]
    rw [ruleTagNormal] at t
    have old:=(Identity.identityAdmittedExact _).mp hp
    rcases old.2.2.2.1 with z|o
    · have nz:F (Identity.ruleM p i)≠Z:=by rcases t with t|t <;> rw [t] <;> exact Equations.nz _
      rw [Identity.ruleAtZero _ _ z] at nz t
      have ts:=principalPosTags _ _ nz
      rcases t with x|x <;> rw [x] at ts <;>
        rcases ts with y|y|y <;>
        first | exact False.elim (litNe 1 2 (by decide) y) | exact False.elim (litNe 1 3 (by decide) y) | exact False.elim (litNe 1 5 (by decide) y) | exact False.elim (litNe 4 2 (by decide) y) | exact False.elim (litNe 4 3 (by decide) y) | exact False.elim (litNe 4 5 (by decide) y)
    · rw [Identity.ruleAtOne _ _ o,Identity.ruleAtOne _ _ o]
  · rw [ruleTagPending,ruleTagPending]

theorem binaryRankEqual (s i j:M)(h:Valid s)(t:F (ResourceIdentity.ruleM s i)=lit 1∨F (ResourceIdentity.ruleM s i)=lit 4):
    equalRank s i=equalRank s j:=by
  have tag:=binaryTagStable s i j h t
  have t' : F (ResourceIdentity.ruleM s j)=lit 1∨F (ResourceIdentity.ruleM s j)=lit 4:=by rw [tag];exact t
  rw [equalRankExact,equalRankExact,ite_eq_left t,ite_eq_left t',commonTailExact,commonTailExact,tag]

#print axioms binaryTagStable
#print axioms binaryRankEqual
end PALogic.Spec.PA.Signed.ResourceIdentity
