import OrdinalAnalysisAdaptersPASchematic436.TemplateLowSubstitution
import OrdinalAnalysisAdaptersPAClockReflection436.PositionalTermLaw
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open L2Logic.DirectGraph
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

theorem directTemplatePosEq {n:Nat}(r:GraphMacro n)(o:PR k)(xs:Fin n→PR k)(v:Fin k→M)
    (h:∀i,VTerm (eval (xs i) v)):
    eval (template o r xs) v=eval (templateForm o (termPosEnv xs) (positionalBody r)) v:=by
  apply templateEq r (fun i=>.var i.val) o xs (termPosEnv xs) v h (termPosEnvValid xs v h)
  intro i
  unfold templateTerm termPosEnv
  rw [dite_eq_left i.isLt]

theorem templateFormCongr (o:PR k)(E E':Nat→PR k)(p:PALogic.Spec.PA.Form)(v:Fin k→M)
    (he:∀ i,VTerm (eval (E i) v))(he':∀i,VTerm (eval (E' i) v))
    (h:∀i,eval (E i) v=eval (E' i) v):
    eval (templateForm o E p) v=eval (templateForm o E' p) v:=by
  apply canonicalFormulaEq (templateFormValid _ _ _ he _) (templateFormValid _ _ _ he' _)
  rw [templateFormRaw (Z:M),templateFormRaw (Z:M)]
  apply congrArg (schemaNormEnv Z (eval o v) (L2Logic.L2.ofPA p))
  exact funext (fun i=>congrArg G (h i))

/-- Any direct source graph macro's actual template is safely
substitutable by a low source term. This preserves the precise source
formula code after simultaneous graph argument substitution. -/
theorem directTemplateSubLow {n:Nat}(r:GraphMacro n)(o x u:PR k)(xs:Fin n→PR k)(v:Fin k→M)
    (he:∀ i,VTerm (eval (xs i) v))(hu:VTerm (eval u v))(hx:eval x v≤ₚeval o v):
    eval (mkSubst (template o r xs) x u) v=
      eval (template o r (fun i=>substTermCode x u (xs i))) v:=by
  let E:=termPosEnv xs
  let E':=termPosEnv (fun i=>substTermCode x u (xs i))
  let p:=positionalBody r
  have hE:=termPosEnvValid xs v he
  have hE':=termPosEnvValid (fun i=>substTermCode x u (xs i)) v (fun i=>substTermCodeValid _ _ _ v hu (he i))
  have h₁:=directTemplatePosEq r o xs v he
  have h₂:=directTemplatePosEq r o (fun i=>substTermCode x u (xs i)) v (fun i=>substTermCodeValid _ _ _ v hu (he i))
  have subEq:=templateSubLow o x u E p v hE hu hx
  have h₀:eval (mkSubst (template o r xs) x u) v=eval (mkSubst (templateForm o E p) x u) v:=by
    apply canonicalFormulaEq (validSubst _ _ _ v (templateValid _ _ _ _ he) hu)
      (validSubst _ _ _ v (templateFormValid _ _ _ hE _) hu)
    rw [rawSubst,rawSubst,h₁]
  rw [h₀,subEq,h₂]
  apply templateFormCongr _ _ _ _ _ (fun i=>substTermCodeValid _ _ _ _ hu (hE i)) hE'
  intro i
  unfold termPosEnv
  split
  · rfl
  · apply canonicalTermEq (substTermCodeValid _ _ _ _ hu (validZero _)) (validZero _)
    rw [substTermCodeRaw,rawZero,PALogic.Spec.PA.NumericSyntax.Model.subZero]

theorem directTemplateSafeLow {n:Nat}(r:GraphMacro n)(o x u:PR k)(xs:Fin n→PR k)(v:Fin k→M)
    (he:∀ i,VTerm (eval (xs i) v))(hu:LowTerm o u v):
    at2 safePR (G (eval (template o r xs) v)) (pairN (eval x v) (G (eval u v)))≠Z:=by
  rw [directTemplatePosEq _ _ _ _ he]
  exact templateSafeLow _ _ _ _ _ _ hu
#print axioms directTemplateSubLow
end PALogic.Schematic.Numeric
