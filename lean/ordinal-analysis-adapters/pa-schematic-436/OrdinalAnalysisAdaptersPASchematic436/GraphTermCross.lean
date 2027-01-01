import OrdinalAnalysisAdaptersPASchematic436.GraphLawCongruence
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k l:Nat}
/-- The same literal graph formula under two different compiler parameter
vectors. Canonical source terms, not just numerical values, must agree. -/
theorem graphTermCross {m:Nat}(p:PR m)(o:PR k)(o':PR l)
    (ts:Fin m→PR k)(us:Fin m→PR l)(t:PR k)(u:PR l)(v:Fin k→M)(w:Fin l→M)
    (hT:∀i,VTerm (eval (ts i) v))(hU:∀i,VTerm (eval (us i) w))
    (ht:VTerm (eval t v))(hu:VTerm (eval u w))
    (hargs:∀ i,eval (ts i) v=eval (us i) w)(hres:eval t v=eval u w)
    (hO:eval o v=eval o' w):
    eval (graphTemplate p o ts t) v=eval (graphTemplate p o' us u) w := by
  apply canonicalFormulaEq (graphTemplateValid _ _ _ _ _ hT ht) (graphTemplateValid _ _ _ _ _ hU hu)
  rw [graphTemplateRaw _ _ _ _ _ (Z:M),graphTemplateRaw _ _ _ _ _ (Z:M),hO,hres]
  have he:(fun i=>G (eval (ts i) v))=(fun i=>G (eval (us i) w)):=funext (fun i=>congrArg G (hargs i))
  rw [he]
#print axioms graphTermCross
end PALogic.Schematic.Numeric
