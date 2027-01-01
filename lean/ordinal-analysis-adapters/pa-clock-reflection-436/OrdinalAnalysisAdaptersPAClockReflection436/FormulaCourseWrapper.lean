import OrdinalAnalysisAdaptersPAClockReflection436.FormulaSourceData
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

theorem formulaCourseProofValid (d:FormulaSourceData)(o n a y r:PR k)(v:Fin k→M)
    (hd:d.Valid)(hb:d.Bounded (eval o v))
    (hn:eval n v≤ₚeval o v)(ha:eval a v≤ₚeval o v)(hy:eval y v≤ₚeval o v)
    (hna:eval n v≤ₚeval a v)(hny:eval n v≤ₚeval y v)(hay:eval y v≠eval a v)
    (hr:acceptedM (eval r v))(hf:at1 (form I) (eval r v)<ₚeval n v):
    VProof (eval (formulaCourseProof d o n a y r) v)
      (eval (maskedFormulaGoal o (formAt r) (mkVar a) n) v):=by
  let param:=pairN (pairN (eval o v) (eval n v)) (pairN (eval a v) (eval y v))
  let w:=push (eval r v) (push param Fin.elim0)
  let op:PR 2:=formulaO (.proj 1)
  let np:PR 2:=formulaN (.proj 1)
  let ap:PR 2:=formulaA (.proj 1)
  let fp:PR 2:=formAt (.proj 0)
  have hp:eval (.proj 1:PR 2) w=param:=by rw [Equations.proj];rfl
  have hoo:eval op w=eval o v:=by simp only [op,formulaO,oneE,hp,param,fE,fstPair]
  have hnn:eval np w=eval n v:=by simp only [np,formulaN,oneE,hp,param,fE,gE,fstPair,sndPair]
  have haa:eval ap w=eval a v:=by simp only [ap,formulaA,oneE,hp,param,fE,gE,fstPair,sndPair]
  have hff:eval fp w=eval (formAt r) v:=by unfold fp;rw [formAtRead,formAtRead,Equations.proj];rfl
  have target:eval (maskedFormulaGoal o (formAt r) (mkVar a) n) v=at2 formulaCourseTarget (eval r v) param:=by
    change eval (maskedFormulaGoal o (formAt r) (mkVar a) n) v=eval (maskedFormulaGoal op fp (mkVar ap) np) w
    apply maskedFormulaGoalCross _ _ _ _ _ _ _ _ _ _ hoo.symm hff.symm ?_ hnn.symm (validVar _ _)
    simp only [mkVar,canonTE,PALogic.Spec.PA.Certificate.NumericalCheck.var,taggedModel,haa]
  have h:=formulaCourseValid d (eval o v) (eval n v) (eval a v) (eval y v) (eval r v) hd hb hn ha hy hna hny hay hr hf
  rw [target]
  unfold formulaCourseProof formulaParameter;rw [twoE,pairE,pairE,pairE]
  exact h
#print axioms formulaCourseProofValid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
