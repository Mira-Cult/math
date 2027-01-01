import OrdinalAnalysisAdaptersPAClockReflection436.ResourceIdentityProperRule
import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalPoint
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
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

/-- Proper terminal rule prints the actual true signed literal, rather
than the default positive sign of the original internal identity view. -/
def finalRulePR:PR 2:=
  let r:=properRulePR
  let a:=two Identity.trueLiteralPR (one originalP (.proj 0)) .zero
  eqIf (one first r) .zero (view .zero a .zero a) r
def finalRule (s i:M):M:=at2 finalRulePR s i
theorem finalRuleExact (s i:M):finalRule s i=
  if F (properRule s i)=Z then viewM Z (Identity.trueLiteral (original s) Z) Z (Identity.trueLiteral (original s) Z)
  else properRule s i:=by
  unfold finalRule finalRulePR at2
  simp only [eqIfE',oneE,fE,Equations.zero,Equations.proj,twoE,view,pairE];rfl

theorem finalRuleTag (s i:M):rtag (finalRule s i)=F (ResourceIdentity.ruleM s i):=by
  rw [finalRuleExact,←(properRuleFields s i).1]
  unfold rtag
  by_cases t:F (properRule s i)=Z
  · rw [ite_eq_left t,viewM,fstPair,t]
  · rw [ite_eq_right t]

theorem finalRuleLive (s i:M)(nz:F (ResourceIdentity.ruleM s i)≠Z):finalRule s i=properRule s i:=by
  rw [finalRuleExact,(properRuleFields _ _).1,ite_eq_right nz]

theorem terminalRuleLiteral (s i:M)(h:Valid s)(stop:rtag (finalRule s i)=Z):
    member (rprincipal (finalRule s i)) (NormalizedIdentity.endM s)∧literalTruth (rprincipal (finalRule s i)):=by
  rw [finalRuleTag] at stop
  rcases NormalizedIdentity.casesValid s h.1 with ⟨p,hp,rfl⟩|⟨p,j,hp,t,rfl⟩
  · have z:=stop
    rw [ruleTagNormal] at z
    have old:=(Identity.identityAdmittedExact _).mp hp
    have leaf:=Identity.identityLeaf p i Z old z
    rw [finalRuleExact,(properRuleFields _ _).1,ite_eq_left stop,(normalFields _).2.1,rprincipal,viewM,sndPair,fstPair,NormalizedIdentity.endNormal]
    refine ⟨leaf.2.1,?_⟩
    apply (literalTruthRead _).mpr
    right
    rcases leaf.2.2 with ⟨e,tr⟩|⟨e,tr⟩
    · rw [e,rawPos,fstPair,sndPair]
      refine ⟨leSucc (leZ _),?_,leaf.1,?_⟩
      · rw [signedValidExact,fstPair,sndPair]
        exact .inl ⟨.inl rfl,old.1⟩
      · rw [ite_eq_left tr]
    · rw [e,rawNeg,fstPair,sndPair]
      refine ⟨leR _,?_,leaf.1,?_⟩
      · rw [signedValidExact,fstPair,sndPair]
        exact .inl ⟨.inr rfl,old.1⟩
      · rw [ite_eq_right tr]
  · rw [ruleTagPending] at stop
    exact False.elim (ne 2 0 (by decide) stop)

#print axioms finalRuleTag
#print axioms terminalRuleLiteral
end PALogic.Spec.PA.Signed.ResourceIdentity
