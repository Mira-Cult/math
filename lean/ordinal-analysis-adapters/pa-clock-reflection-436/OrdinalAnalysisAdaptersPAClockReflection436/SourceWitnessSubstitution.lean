import OrdinalAnalysisAdaptersPAClockReflection436.SourceAgreementSubstitution
import OrdinalAnalysisAdaptersPAClockReflection436.SourceWitnessFormula
import OrdinalAnalysisAdaptersPAClockReflection436.DirectTemplateSubstitution
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open L2Logic.DirectGraph
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

theorem rawWitnessSubstitution (truth:Bool)(o f e x u:PR k)(v:Fin k→M)
    (he:VTerm (eval e v))(hu:VTerm (eval u v))(hx:eval x v≤ₚeval o v):
    eval (mkSubst (rawWitnessCode truth o f e) x u) v=
      eval (rawWitnessCode truth o f (substTermCode x u e)) v:=by
  let r:GraphMacro 2:=rawDirect truth (.var 0) (.var 1)
  let ts:=args2 (numeralAt f) e
  let ts':=args2 (numeralAt f) (substTermCode x u e)
  have hts:∀i,VTerm (eval (ts i) v):=by intro i;exact Fin.cases (numeralAtValid _ _) (fun _=>he) i
  have hts':∀i,VTerm (eval (ts' i) v):=by intro i;exact Fin.cases (numeralAtValid _ _) (fun _=>substTermCodeValid _ _ _ _ hu he) i
  have hss:∀i,VTerm (eval (substTermCode x u (ts i)) v):=fun i=>substTermCodeValid _ _ _ _ hu (hts i)
  change eval (mkSubst (template o r ts) x u) v=eval (template o r ts') v
  rw [directTemplateSubLow _ _ _ _ _ _ hts hu hx,directTemplatePosEq _ _ _ _ hss,directTemplatePosEq _ _ _ _ hts']
  apply templateFormCongr _ _ _ _ _
    (termPosEnvValid _ _ hss) (termPosEnvValid _ _ hts')
  intro i
  unfold termPosEnv
  split
  · rename_i hi
    refine Fin.cases (numeralSubstInvariant _ _ _ _ hu) (fun _=>rfl) (⟨i,hi⟩:Fin 2)
  · rfl

theorem rawWitnessSubstitutionSafe (truth:Bool)(o f e x u:PR k)(v:Fin k→M)
    (he:VTerm (eval e v))(hu:LowTerm o u v):
    at2 safePR (Aperture.PRA.Packed.G (eval (rawWitnessCode truth o f e) v)) (pairN (eval x v) (Aperture.PRA.Packed.G (eval u v)))≠Z:=by
  unfold rawWitnessCode
  exact directTemplateSafeLow _ _ _ _ _ _ (fun i=>Fin.cases (numeralAtValid _ _) (fun _=>he) i) hu
#print axioms rawWitnessSubstitution
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
