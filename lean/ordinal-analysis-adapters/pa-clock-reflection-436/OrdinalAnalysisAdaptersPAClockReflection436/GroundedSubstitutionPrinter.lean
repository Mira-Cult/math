import OrdinalAnalysisAdaptersPAClockReflection436.GroundedSubstitutionSource
import OrdinalAnalysisAdaptersPAClockReflection436.SourceTermSubstitution
import OrdinalAnalysisAdaptersPAClockReflection436.SourceMPGenInversion
import OrdinalAnalysisAdaptersPAModel436.SourceGroundingPrinter
import OrdinalAnalysisAdaptersPAClockReflection436.TermGroundingValue
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]

/-- Original source row fields, numerical grounding at the actual valuation,
and the literal quantified-body hole. No search or abstract term selection. -/
def sourceGroundTermPR (slot:Nat):PR 2:=groundTermPR (one second (one (sourceFieldPR slot) (.proj 0))) (.proj 1)
def sourceGroundBodyPR (slot:Nat):PR 2:=groundExceptPR (one second (one (sourceFieldPR slot) (.proj 0))) (.proj 1) (one (sourceFieldPR 0) (.proj 0))
abbrev sourceGroundTerm (slot:Nat)(d e:M):M:=at2 (sourceGroundTermPR slot) d e
abbrev sourceGroundBody (slot:Nat)(d e:M):M:=at2 (sourceGroundBodyPR slot) d e

theorem sourceGroundTermRead (slot:Nat)(d e:M):sourceGroundTerm slot d e=groundTerm (G (sourceField slot d)) e:=by
  unfold sourceGroundTerm sourceGroundTermPR at2
  rw [groundTermPrinter,oneE,gE,oneE,Equations.proj,Equations.proj];rfl

theorem sourceGroundBodyRead (slot:Nat)(d e:M):sourceGroundBody slot d e=groundExcept (G (sourceField slot d)) e (sourceField 0 d):=by
  unfold sourceGroundBody sourceGroundBodyPR at2
  rw [groundExceptPrinter,oneE,gE,oneE,Equations.proj,Equations.proj,oneE,Equations.proj];rfl

theorem acceptedAllElimGroundedMachine (d f e:M)(h:VProof d f)(tag:F (G d)=lit 7):
    let x:=sourceField 0 d
    let T:=sourceGroundTerm 1 d e
    let P:=sourceGroundBody 2 d e
    VTerm (sourceField 1 d)∧VForm (sourceField 2 d)∧
      at1 termHeightPR T≠Z∧(∀ z:M,at2 varPR T z=Z)∧
      at2 termEvalPR T e=at2 termEvalPR (G (sourceField 1 d)) e∧
      ground (G f) e=impN (allN x P) (substN P x T):=by
  dsimp only
  obtain ⟨x,t,p,w,tv,pv,hs,eq⟩:=acceptedAllElimGroundedRead d f e h tag
  have dw:G d=parentCode 7 [x,t,p]:=by unfold parentCode;rw [←w,←tag,decodePair]
  have r0:sourceField 0 d=x:=sourceFieldOn 0 7 _ _ dw
  have r1:sourceField 1 d=t:=sourceFieldOn 1 7 _ _ dw
  have r2:sourceField 2 d=p:=sourceFieldOn 2 7 _ _ dw
  rw [sourceGroundTermRead,sourceGroundBodyRead,r0,r1,r2]
  have th:=((vTermIff _).mp tv).2
  exact ⟨tv,pv,termGroundValid _ _ th _,fun z=>groundTermClosed _ _ z th,termGroundValue _ _ th _,eq⟩

theorem acceptedEqSubstGroundedMachine (d f e:M)(h:VProof d f)(tag:F (G d)=lit 9):
    let x:=sourceField 0 d
    let T:=sourceGroundTerm 1 d e
    let U:=sourceGroundTerm 2 d e
    let P:=sourceGroundBody 3 d e
    VTerm (sourceField 1 d)∧VTerm (sourceField 2 d)∧VForm (sourceField 3 d)∧
      at1 termHeightPR T≠Z∧at1 termHeightPR U≠Z∧(∀ z:M,at2 varPR T z=Z)∧(∀ z:M,at2 varPR U z=Z)∧
      at2 termEvalPR T e=at2 termEvalPR (G (sourceField 1 d)) e∧
      at2 termEvalPR U e=at2 termEvalPR (G (sourceField 2 d)) e∧
      ground (G f) e=impN (eqN T U) (impN (substN P x T) (substN P x U)):=by
  dsimp only
  obtain ⟨x,t,u,p,w,tv,uv,pv,hs,hu,eq⟩:=acceptedEqSubstGroundedRead d f e h tag
  have dw:G d=parentCode 9 [x,t,u,p]:=by unfold parentCode;rw [←w,←tag,decodePair]
  have r0:sourceField 0 d=x:=sourceFieldOn 0 9 _ _ dw
  have r1:sourceField 1 d=t:=sourceFieldOn 1 9 _ _ dw
  have r2:sourceField 2 d=u:=sourceFieldOn 2 9 _ _ dw
  have r3:sourceField 3 d=p:=sourceFieldOn 3 9 _ _ dw
  rw [sourceGroundTermRead,sourceGroundTermRead,sourceGroundBodyRead,r0,r1,r2,r3]
  have th:=((vTermIff _).mp tv).2
  have uh:=((vTermIff _).mp uv).2
  exact ⟨tv,uv,pv,termGroundValid _ _ th _,termGroundValid _ _ uh _,fun z=>groundTermClosed _ _ z th,fun z=>groundTermClosed _ _ z uh,termGroundValue _ _ th _,termGroundValue _ _ uh _,eq⟩

#print axioms acceptedAllElimGroundedMachine
#print axioms acceptedEqSubstGroundedMachine
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
