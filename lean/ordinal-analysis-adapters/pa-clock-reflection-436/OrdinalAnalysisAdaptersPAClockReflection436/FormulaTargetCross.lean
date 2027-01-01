import OrdinalAnalysisAdaptersPAClockReflection436.MaskedFormulaGoal
import OrdinalAnalysisAdaptersPAClockReflection436.DirectQuantifierProof
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open L2Logic.DirectGraph
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k l:Nat}

theorem templateFormCross (o:PR k)(o':PR l)(E:Nat→PR k)(E':Nat→PR l)(p:PALogic.Spec.PA.Form)
    (v:Fin k→M)(w:Fin l→M)(he:∀i,VTerm (eval (E i) v))(he':∀i,VTerm (eval (E' i) w))
    (ho:eval o v=eval o' w)(h:∀i,eval (E i) v=eval (E' i) w):
    eval (templateForm o E p) v=eval (templateForm o' E' p) w:=by
  apply canonicalFormulaEq (templateFormValid _ _ _ he _) (templateFormValid _ _ _ he' _)
  rw [templateFormRaw (Z:M),templateFormRaw (Z:M),ho]
  apply congrArg (schemaNormEnv Z (eval o' w) (L2Logic.L2.ofPA p))
  exact funext (fun i=>congrArg Aperture.PRA.Packed.G (h i))

theorem directTemplateCross {n:Nat}(r:GraphMacro n)(o:PR k)(o':PR l)(xs:Fin n→PR k)(ys:Fin n→PR l)
    (v:Fin k→M)(w:Fin l→M)
    (hx:∀i,VTerm (eval (xs i) v))(hy:∀i,VTerm (eval (ys i) w))(ho:eval o v=eval o' w)
    (h:∀i,eval (xs i) v=eval (ys i) w):
    eval (template o r xs) v=eval (template o' r ys) w:=by
  rw [directTemplatePosEq _ _ _ _ hx,directTemplatePosEq _ _ _ _ hy]
  apply templateFormCross _ _ _ _ _ _ _ (termPosEnvValid _ _ hx) (termPosEnvValid _ _ hy) ho
  intro i;unfold termPosEnv;split
  · exact h _
  · simp only [mkZero,canonTE,zero,taggedModel,Equations.zero]

theorem maskedFormulaGoalCross (o f e n:PR k)(O F E N:PR l)(v:Fin k→M)(w:Fin l→M)
    (ho:eval o v=eval O w)(hf:eval f v=eval F w)(he:eval e v=eval E w)(hn:eval n v=eval N w)
    (hv:VTerm (eval e v)):
    eval (maskedFormulaGoal o f e n) v=eval (maskedFormulaGoal O F E N) w:=by
  have ctx:eval (maskedContext sourceFreeMask o e n f) v=eval (maskedContext sourceFreeMask O E N F) w:=by
    unfold maskedContext maskParam
    rw [twoE,twoE,pairE,pairE,pairE,pairE,ho,hf,he,hn]
  have raw:eval (rawWitnessCode true o f e) v=eval (rawWitnessCode true O F E) w:=by
    unfold rawWitnessCode
    apply directTemplateCross _ _ _ _ _ _ _ (fun i=>Fin.cases (numeralAtValid _ _) (fun _=>hv) i)
      (fun i=>Fin.cases (numeralAtValid _ _) (fun _=>he ▸ hv) i) ho
    intro i;refine Fin.cases ?_ (fun _=>he) i
    simp only [args2,Fin.cases_zero,numeralAt,oneE,hf]
  unfold maskedFormulaGoal
  simp only [mkImp,canonFE,imp,binModel,rawModel,sndPair,ctx,raw,hf]
#print axioms maskedFormulaGoalCross
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
