import OrdinalAnalysisAdaptersPAClockReflection436.SourceFreeSupport
import OrdinalAnalysisAdaptersPAClockReflection436.SourceWitnessFormula
import OrdinalAnalysisAdaptersPAClockReflection436.MaskedAgreementFree
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

/-- The source implication for an original admitted raw formula. The
antecedent tracks exactly its syntactic free-variable support. -/
def maskedFormulaGoal (o f e n:PR k):PR k:=
  mkImp (maskedContext sourceFreeMask o e n f) (mkImp (canonF f) (rawWitnessCode true o f e))

theorem maskedFormulaGoalValid (o f e n:PR k)(v:Fin k→M)
    (he:VTerm (eval e v))(hf:VForm (eval (canonF f) v)):
    VForm (eval (maskedFormulaGoal o f e n) v):=
  validImp _ _ v (maskedContextValid _ _ _ _ _ _ he)
    (validImp _ _ v hf (rawWitnessCodeValid _ _ _ _ _ he))

theorem maskedSourceCtxAbsent (o f e n:PR k)(v:Fin k→M)(z:M)
    (he:at2 varPR (Aperture.PRA.Packed.G (eval e v)) z=Z)(hf:at2 freePR (eval f v) z=Z):
    at2 freePR (Aperture.PRA.Packed.G (eval (maskedContext sourceFreeMask o e n f) v)) z=Z := by
  rw [maskedContext,twoE,maskParam,pairE,pairE]
  exact maskedFormulaAbsent _ _ _ _ _ _
    he (by rw [sourceFreeMaskRead];exact hf)
#print axioms maskedSourceCtxAbsent
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
