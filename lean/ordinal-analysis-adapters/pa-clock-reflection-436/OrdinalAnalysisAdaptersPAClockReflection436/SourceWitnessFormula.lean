import OrdinalAnalysisAdaptersPAClockReflection436.DirectGraphTemplate
import OrdinalAnalysisAdaptersPAClockReflection436.DirectGraphWitness
import OrdinalAnalysisAdaptersPAClockReflection436.TermLawParity
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open L2Logic.DirectGraph
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

def rawWitnessCode (truth:Bool)(o f e:PR k):PR k:=
  template o (rawDirect truth (.var 0) (.var 1)) (args2 (numeralAt f) e)

theorem rawWitnessCodeValid (truth:Bool)(o f e:PR k)(v:Fin k→M)(he:VTerm (eval e v)):
    VForm (eval (rawWitnessCode truth o f e) v):=by
  apply templateValid
  intro j;refine Fin.cases (numeralAtValid _ _) (fun _=>he) j

end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
