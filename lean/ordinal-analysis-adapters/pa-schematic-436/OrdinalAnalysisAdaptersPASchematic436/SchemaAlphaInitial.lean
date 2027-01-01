import OrdinalAnalysisAdaptersPASchematic436.SchemaAlphaEnv
import OrdinalAnalysisAdaptersPAModel436.PALogicalAlphaSize

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]

theorem schemaNormInitial (v : Fin 1→M) (h : VForm (v 0)) (o : M)
    (ha : G (v 0)<ₚo) (p : Form) (hp : rawForm v p<ₚo) :
    at2 logicalAlphaRawPR (rawForm v p) o=
      schemaNormEnv (at2 logicalAlphaRawPR (G (v 0)) o) o p (fun i=>pairN Z (varName v i)) := by
  let A := at2 logicalAlphaRawPR (G (v 0)) o
  have hAv : at1 formHeightPR A≠Z := logicalAlphaValidRaw o _ ((vFormIff _).mp h).2
  have hAs : at1 logicalSizePR A=at1 logicalSizePR (G (v 0)) :=
    logicalAlphaSize o _ ((vFormIff _).mp h).2
  induction p with
  | eq t u=>rw [formRawEq,logicalAlphaAtom 0 _ _ _ (Or.inl rfl),schemaNormEnv,termEnvInitial,termEnvInitial]
  | lt t u=>rw [formRawLt,logicalAlphaAtom 1 _ _ _ (Or.inr rfl),schemaNormEnv,termEnvInitial,termEnvInitial]
  | mem t X=>
    have ho : (Z:M)<ₚ o := ltOfLELT (leZ _) ha
    have safe : at2 safePR (G (v 0)) (pairN Z (rawTerm v t))≠Z := by
      rw [safeBounded (cutName v) Z (rawTerm v t) (fun y hy=>termLowFree v t y hy) _ (lowLtOffset v) ((vFormIff _).mp h).2]
      exact Equations.nz _
    rw [formRawMem,logicalAlphaSubstitute o Z _ ho (termRawValid v t) _ ha ((vFormIff _).mp h).2 safe,schemaNormEnv,termEnvInitial]
  | imp p q ih jh=>
    rw [formRawImp] at hp ⊢
    have bp : rawForm v p<ₚo := ltOfLELT (leftNestedLE _ _ _) hp
    have bq : rawForm v q<ₚo := ltOfLELT (rightNestedLE _ _ _) hp
    rw [logicalAlphaImp,schemaNormEnv,ih bp,jh bq]
  | neg p ih=>
    rw [formRawNeg] at hp ⊢
    rw [logicalAlphaNeg,schemaNormEnv,ih (ltOfLELT (sndSmall _ _) hp)]
  | all0 x p ih=>
    rw [formRawAll] at hp ⊢
    have bp : rawForm v p<ₚo := ltOfLELT (rightNestedLE _ _ _) hp
    have bx : varName v x<ₚo := ltOfLELT (leftNestedLE _ _ _) hp
    rw [logicalAlphaAll,logicalSizeAll,schemaSizeActual v h p,schemaNormEnv,ih bp]
    have e := schemaSizeCongr A (G (v 0)) hAs p
    let y := o⊕ₚ S (schemaSize A p)
    have ey : o⊕ₚ S (schemaSize (G (v 0)) p)=y := by unfold y;rw [e]
    change pairN (lit 5) (pairN (o⊕ₚ S (schemaSize (G (v 0)) p))
      (at2 formSubPR (schemaNormEnv A o p (fun i=>pairN Z (varName v i)))
        (pairN (varName v x) (pairN Z (o⊕ₚ S (schemaSize (G (v 0)) p)))))) =
      pairN (lit 5) (pairN y (schemaNormEnv A o p (envSet (fun i=>pairN Z (varName v i)) x (pairN Z y))))
    rw [ey]
    have hf : at2 freePR A (varName v x)=Z :=
      logicalAlphaFreeLow o _ (leTrans (leStep _) bx) _ ((vFormIff _).mp h).2
        (formFreeAbove _ _ (lowLtShift v x) ((vFormIff _).mp h).2)
    have hs : at2 safePR A (pairN Z (pairN Z (varName v x)))≠Z := by
      unfold A
      rw [logicalAlphaSafeOutside o Z _ _ ((vFormIff _).mp h).2 (Or.inl (leTrans (leStep _) bx))]
      exact Equations.nz _
    rw [schemaNormSub A o (varName v x) (pairN Z y) hAv (leTrans (leStep _) bx) (Or.inr hf) hs]
    congr 2
    apply congrArg (schemaNormEnv A o p)
    funext i
    unfold envSet
    rw [subVar]
    by_cases he : i=x
    · subst i;rw [ite_eq_left rfl,ite_eq_left rfl]
    · rw [ite_eq_right he,ite_eq_right (fun f=>he (shiftedInjective v x i f).symm)]
  | all1 X p ih=>exact ih hp

#print axioms schemaNormInitial
end PALogic.Schematic.Numeric
