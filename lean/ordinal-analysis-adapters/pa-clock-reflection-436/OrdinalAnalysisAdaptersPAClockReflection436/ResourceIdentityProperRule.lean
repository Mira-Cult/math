import OrdinalAnalysisAdaptersPAClockReflection436.ResourceIdentityCapStep
import OrdinalAnalysisAdaptersPAClockReflection436.ResourceTransport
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

/-- A proper unary disjunction records the side selected by the fixed
two-stage order, not the unrelated original numeral reply. Its actual
principal, branch and all other rule tags are unchanged. -/
def properRulePR:PR 2:=
  let r:=ResourceIdentity.rulePR
  let t:=one first r
  let g:=one second r
  let p:=one first g
  let w:=one second g
  eqIf t (constant 2) (view t p (one modeP (.proj 0)) (one second w)) r
def properRule (s i:M):M:=at2 properRulePR s i
theorem properRuleExact (s i:M):
    properRule s i=if F (ResourceIdentity.ruleM s i)=lit 2 then
      viewM (F (ResourceIdentity.ruleM s i)) (F (G (ResourceIdentity.ruleM s i))) (mode s) (G (G (G (ResourceIdentity.ruleM s i))))
      else ResourceIdentity.ruleM s i:=by
  unfold properRule properRulePR at2
  simp only [eqIfE',oneE,fE,gE,constE,view,pairE,Equations.proj];rfl

theorem properRuleFields (s i:M):
    F (properRule s i)=F (ResourceIdentity.ruleM s i)∧
    F (G (properRule s i))=F (G (ResourceIdentity.ruleM s i))∧
    G (G (G (properRule s i)))=G (G (G (ResourceIdentity.ruleM s i)))∧
    F (G (G (properRule s i)))=(if F (ResourceIdentity.ruleM s i)=lit 2 then mode s else F (G (G (ResourceIdentity.ruleM s i)))):=by
  rw [properRuleExact]
  by_cases t:F (ResourceIdentity.ruleM s i)=lit 2
  · rw [ite_eq_left t,ite_eq_left t];simp only [viewM,fstPair,sndPair,and_self]
  · rw [ite_eq_right t,ite_eq_right t];exact ⟨rfl,rfl,rfl,rfl⟩

theorem properDisjNormalSide (p i:M)(h:F (ResourceIdentity.ruleM (normalM p) i)=lit 2):
    F (G (G (properRule (normalM p) i)))=Z:=by
  rw [(properRuleFields _ _).2.2.2,ite_eq_left h,(normalFields _).1]
theorem properDisjPendingSide (p j i:M):F (G (G (properRule (pendingM p j) i)))=O:=by
  rw [(properRuleFields _ _).2.2.2,ite_eq_left (ruleTagPending _ _ _),(pendingFields _ _).1]

theorem properWitnessCap (s i n:M)(h:Valid s)(hc:cap s≤ₚn)(hi:i≤ₚn):
    F (G (G (properRule s i)))≤ₚn:=by
  rw [(properRuleFields _ _).2.2.2]
  by_cases tag:F (ResourceIdentity.ruleM s i)=lit 2
  · rw [ite_eq_left tag]
    have b:=leTrans (resourcePositive (NormalizedIdentity.endM s)) ((capBounds _ _).mp hc).1
    rcases NormalizedIdentity.casesValid s h.1 with ⟨p,hp,rfl⟩|⟨p,j,hp,t,rfl⟩
    · rw [(normalFields _).1];exact leZ _
    · rw [(pendingFields _ _).1];exact b
  · rw [ite_eq_right tag];exact witnessCap _ _ _ h hc hi

theorem properStepLocal (s i:M)(h:Valid s)(live:NormalizedIdentity.Live s i):
    let v:=properRule s i
    member (F (G v)) (NormalizedIdentity.endM s)∧
      (if F v=lit 3 then pairIntro (G (G (G v))) (absent (F (G (G v)))) (NormalizedIdentity.endM s) (nextEnd s i)
       else unaryIntro (G (G (G v))) (NormalizedIdentity.endM s) (nextEnd s i)):=by
  dsimp only
  have f:=properRuleFields s i
  rw [f.1,f.2.1,f.2.2.1,f.2.2.2]
  by_cases t:F (ResourceIdentity.ruleM s i)=lit 3
  · rw [ite_eq_left t,ite_eq_right (by rw [t];exact fun e=> (by decide : (3:Nat)≠2) (litInjective _ _ e))]
    have l:=stepLocal s i h live
    dsimp only at l
    rwa [ite_eq_left t] at l
  · rw [ite_eq_right t]
    have l:=stepLocal s i h live
    dsimp only at l
    rwa [ite_eq_right t] at l

#print axioms properRuleFields
#print axioms properWitnessCap
#print axioms properStepLocal
end PALogic.Spec.PA.Signed.ResourceIdentity
