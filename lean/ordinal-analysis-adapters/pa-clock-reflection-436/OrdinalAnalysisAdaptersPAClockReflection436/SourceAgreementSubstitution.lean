import OrdinalAnalysisAdaptersPAClockReflection436.SourceAgreementRead
import OrdinalAnalysisAdaptersPASchematic436.TemplateLowSubstitution
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

theorem numeralSubstInvariant (x u i:PR k)(v:Fin k→M)(hu:VTerm (eval u v)):
    eval (substTermCode x u (numeralAt i)) v=eval (numeralAt i) v := by
  apply canonicalTermEq (substTermCodeValid _ _ _ _ hu (numeralAtValid _ _)) (numeralAtValid _ _)
  rw [substTermCodeRaw]
  apply termSubAbsent
  · exact (vTermIff _).mp (numeralAtValid _ _) |>.2
  · rw [numeralAtRaw,numeralNoVar]

/-- A fresh environment-variable substitution changes only the actual
environment term in an agreement atom, never its source index/variable. -/
theorem lookupGraphSubstitution (o i e x u:PR k)(v:Fin k→M)
    (he:VTerm (eval e v))(hu:VTerm (eval u v))(hx:eval x v≤ₚeval o v)
    (hne:eval x v≠eval i v):
    eval (mkSubst (lookupGraph o i e (mkVar i)) x u) v=
    eval (lookupGraph o i (substTermCode x u e) (mkVar i)) v:=by
  unfold lookupGraph
  let ts:Fin 2→PR k:=Fin.cases (numeralAt i) (fun _:Fin 1=>e)
  have ht:∀ j,VTerm (eval (ts j) v):=by
    intro j;refine Fin.cases (numeralAtValid _ _) (fun _=>he) j
  rw [graphTemplateSubLow _ _ _ _ _ _ _ ht (validVar _ _) hu hx]
  apply graphTemplateCongr _ _ _ _ _ _ _ _ (fun j=>substTermCodeValid _ _ _ _ hu (ht j))
    (fun j=>Fin.cases (numeralAtValid _ _) (fun _=>substTermCodeValid _ _ _ _ hu he) j)
    (substTermCodeValid _ _ _ _ hu (validVar _ _)) (validVar _ _)
  · intro j
    refine Fin.cases ?_ (fun j=>?_) j
    · exact numeralSubstInvariant x u i v hu
    · rfl
  · apply canonicalTermEq (substTermCodeValid _ _ _ _ hu (validVar _ _)) (validVar _ _)
    rw [substTermCodeRaw,rawVar,varN]
    change at2 termSubPR (pairN Z (eval i v)) (pairN (eval x v) (G (eval u v)))=pairN Z (eval i v)
    rw [subVar,ite_eq_right hne]
  · rfl

theorem lookupGraphSubstitutionSafe (o i e x u:PR k)(v:Fin k→M)(hu:LowTerm o u v):
    at2 safePR (G (eval (lookupGraph o i e (mkVar i)) v)) (pairN (eval x v) (G (eval u v)))≠Z:=by
  unfold lookupGraph
  exact graphTemplateSafeLow _ _ _ _ _ _ _ hu
#print axioms lookupGraphSubstitution
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
