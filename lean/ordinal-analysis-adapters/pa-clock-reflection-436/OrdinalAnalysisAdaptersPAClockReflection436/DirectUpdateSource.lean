import OrdinalAnalysisAdaptersPAClockReflection436.DirectTermLaws
import OrdinalAnalysisAdaptersPAClockReflection436.DirectLawCertificates
import OrdinalAnalysisAdaptersPAClockReflection436.DirectTemplateSubstitution
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.DirectGraph
open L2Logic.PredicateMacro (Arg)
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M] {k:Nat}
attribute [local instance] Classical.propDecidable

def differentPR:PR 2:=eqIf (.proj 0) (.proj 1) .zero (constant 1)
theorem differentExact (i x:M):at2 differentPR i x=O↔i≠x:=by
  unfold at2 differentPR
  simp only [eqIfE',Equations.proj,constE,Equations.zero]
  change (if i=x then Z else O)=O ↔ _
  by_cases h:i=x <;> simp only [h,ite_true,ite_false,eq_self,iff_true,iff_false,show (Z:M)≠O from Ne.symm (Equations.nz _),not_false_eq_true,not_true_eq_false] <;> simp [h]

def updateMissFlagBody:GraphMacro 6:=
  .imp (andG (twoG differentPR (.var 0) (.var 1) (.succ .zero))
    (andG (updateDirect (.var 1) (.var 2) (.var 3) (.var 4))
      (lookupDirect (.var 0) (.var 3) (.var 5))))
    (lookupDirect (.var 0) (.var 4) (.var 5))

theorem updateMissFlagValid (B:Nat→M→Prop)(ind:FullInduction B):
    holds (M:=M) (closeG 6 updateMissFlagBody) Fin.elim0 := by
  rw [closeHolds,updateMissFlagBody]
  simp only [holds,holdsAnd,updateDirect,lookupDirect,holdsThree,holdsTwo,Arg.val]
  intro a h
  rw [←h.2.1,dynamicSetExact B ind,ite_eq_right]
  · exact h.2.2
  · exact (differentExact _ _).mp h.1

def updateTotalBody:GraphMacro 3:=
  exG (updateDirect (.var 1) (.var 2) (.var 3) (.var 0))

theorem updateTotalValid:holds (M:=M) (closeG 3 updateTotalBody) Fin.elim0 := by
  rw [closeHolds]
  intro xs
  unfold updateTotalBody
  rw [holdsEx]
  refine ⟨at3 dynamicSetPR (xs 0) (xs 1) (xs 2),?_⟩
  rw [updateDirect,holdsThree]
  let y:=at3 dynamicSetPR (xs 0) (xs 1) (xs 2)
  change at3 dynamicSetPR (Fin.cases y xs (Fin.succ 0)) (Fin.cases y xs (Fin.succ 1))
    (Fin.cases y xs (Fin.succ 2))=y
  rw [Fin.cases_succ,Fin.cases_succ,Fin.cases_succ]

theorem updateTotalPositionalDerives : PALogic.Spec.PA.Derives (positionalLaw updateTotalBody):=
  positionalFromClosed _ (fun _ _ _ _ _=>updateTotalValid)

theorem updateHitPositionalDerives : PALogic.Spec.PA.Derives (positionalLaw updateHitDirectBody):=
  positionalFromClosed _ (fun _ _ _ B ind=>updateHitDirectValid B ind)

theorem updateMissFlagPositionalDerives : PALogic.Spec.PA.Derives (positionalLaw updateMissFlagBody):=
  positionalFromClosed _ (fun _ _ _ B ind=>updateMissFlagValid B ind)

def updateGraph (o x u e e':PR k):PR k :=
  graphTemplate dynamicSetPR o (args3 (numeralAt x) u e) e'

theorem updateGraphValid (o x u e e':PR k)(v:Fin k→M)
    (hu:VTerm (eval u v))(he:VTerm (eval e v))(he':VTerm (eval e' v)):
    VForm (eval (updateGraph o x u e e') v):=by
  unfold updateGraph;apply graphTemplateValid _ _ _ _ _ ?_ he'
  intro j;refine Fin.cases (numeralAtValid _ _) (fun q=>Fin.cases hu (fun z=>Fin.cases he (fun w=>w.elim0) z) q) j
#print axioms updateMissFlagPositionalDerives
#print axioms updateTotalPositionalDerives
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
