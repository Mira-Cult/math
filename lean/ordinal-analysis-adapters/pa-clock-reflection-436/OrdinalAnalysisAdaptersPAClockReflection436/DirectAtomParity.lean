import OrdinalAnalysisAdaptersPAClockReflection436.DirectAtomSource
import OrdinalAnalysisAdaptersPAClockReflection436.DirectGraphTemplate
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Schematic.Numeric
open L2Logic.DirectGraph
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M] {k:Nat}
def atomNativeTemplate (l neg:Bool)(x y:PR k):PR k :=
  let p:=if l then mkLt x y else mkEq x y
  if neg then mkNeg p else p
theorem atomGraphTemplateEq (l neg:Bool)(o:PR k)(E:Nat→PR k)(xs:Fin k→M)
    (he:∀ i,VTerm (eval (E i) xs)):
    eval (templateForm o E (atomGraphBridgeBody l neg)) xs=
      eval (mkImp (atomNativeTemplate l neg (E 0) (E 1))
        (template o (atomTruthG (n:=2) l neg (.var 0) (.var 1)) (fun i=>E i.val))) xs := by
  have h:=templateEq (atomTruthG (n:=2) l neg (.var 0) (.var 1)) (fun i=>.var i.val) o (fun i=>E i.val) E xs (fun i=>he i.val) he (fun i=>rfl)
  unfold atomGraphBridgeBody
  simp only [templateForm,atomGraphBody]
  have hv:VForm (eval (atomNativeTemplate l neg (E 0) (E 1)) xs):=by
    cases l <;> cases neg <;> simp only [atomNativeTemplate,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false]
    all_goals first | exact validEq _ _ _ (he 0) (he 1) | exact validLt _ _ _ (he 0) (he 1) | exact validNeg _ _ (validEq _ _ _ (he 0) (he 1)) | exact validNeg _ _ (validLt _ _ _ (he 0) (he 1))
  apply canonicalFormulaEq (validImp _ _ _ (templateFormValid _ _ _ he _) (templateFormValid _ _ _ he _)) (validImp _ _ _ hv (templateValid _ _ _ _ (fun i=>he i.val)))
  rw [rawImp,rawImp,←h]
  cases l <;> cases neg <;> rfl
#print axioms atomGraphTemplateEq
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
