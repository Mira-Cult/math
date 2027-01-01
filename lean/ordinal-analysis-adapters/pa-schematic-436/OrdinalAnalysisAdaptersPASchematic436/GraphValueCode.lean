import OrdinalAnalysisAdaptersPASchematic436.GraphSuccAssembly
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k l:Nat}

def graphValueCode {m:Nat}(p:PR m)(o:PR k)(ts:Fin m→PR k):PR k :=
  graphNumeral p o ts (.comp p ts)

/-- Exact cross-arity numeric formula code readback. This is used when
a recursive proof is evaluated on a different parameter vector. -/
theorem graphNumeralCross {m:Nat}(p:PR m)(o:PR k)(o':PR l)
    (ts:Fin m→PR k)(us:Fin m→PR l)(t:PR k)(u:PR l)(v:Fin k→M)(w:Fin l→M)
    (hargs:∀ i,eval (ts i) v=eval (us i) w)(hres:eval t v=eval u w)
    (hO:eval o v=eval o' w):
    eval (graphNumeral p o ts t) v=eval (graphNumeral p o' us u) w := by
  apply canonicalFormulaEq (graphNumeralValid _ _ _ _ _) (graphNumeralValid _ _ _ _ _)
  unfold graphNumeral
  rw [graphTemplateRaw _ _ _ _ _ (Z:M),graphTemplateRaw _ _ _ _ _ (Z:M),hO]
  have he:(fun i=>G (eval (numeralAt (ts i)) v))=(fun i=>G (eval (numeralAt (us i)) w)):=by
    funext i
    rw [numeralAtRaw,numeralAtRaw,hargs i]
  rw [he,numeralAtRaw,numeralAtRaw,hres]

theorem graphValueCross {m:Nat}(p:PR m)(o:PR k)(o':PR l)
    (ts:Fin m→PR k)(us:Fin m→PR l)(v:Fin k→M)(w:Fin l→M)
    (hargs:∀i,eval (ts i) v=eval (us i) w)(hO:eval o v=eval o' w):
    eval (graphValueCode p o ts) v=eval (graphValueCode p o' us) w := by
  apply graphNumeralCross _ _ _ _ _ _ _ _ _ hargs _ hO
  rw [Equations.comp,Equations.comp]
  exact congrArg (eval p) (funext hargs)

def graphModelFormula {m:Nat}(p:PR m)(o:M)(xs:Fin m→M):M :=
  eval (graphValueCode p (.proj 0) (fun i=>.proj i.succ)) (push o xs)

theorem graphValueRead {m:Nat}(p:PR m)(o:PR k)(xs:Fin m→PR k)(v:Fin k→M):
    eval (graphValueCode p o xs) v=graphModelFormula p (eval o v) (fun i=>eval (xs i) v) := by
  apply graphValueCross
  · intro i;rw [Equations.proj];rfl
  · rw [Equations.proj];rfl

#print axioms graphValueRead
end PALogic.Schematic.Numeric
