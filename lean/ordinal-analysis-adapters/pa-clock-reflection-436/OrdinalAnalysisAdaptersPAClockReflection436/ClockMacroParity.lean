import OrdinalAnalysisAdaptersPAClockReflection436.ClockMacroInstances

/-! Exact normalized formula equality for the actual previous-cut
predicate and the two actual instantiated step-template halves. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace OrdinalAnalysis.PAReflection.Source
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Schematic.Numeric
open L2Logic.PredicateMacro
open BeeperPA.Ordinal.Coding.Model.Canonical
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]

theorem jumpPredNorm (n a o : M) (ha : OnlyZero a)
    (hA : G a<ₚo) (ht : jumpTemplateM a<ₚo) (hi : jumpIntermediateM n a<ₚo)
    (hx0 : varName (va a) 0<ₚo) (hx1 : varName (va a) 1<ₚo) :
    macroPred (predNorm o (at2 jumpPR n a)) =
      fun t=>macroNorm (macroPred (predNorm o a)) (at1 logicalSizePR (predNorm o a)) o
        BeeperPA.Ordinal.Coding.Model.Canonical.jump (Fin.cases t (fun _=>numTerm n)) := by
  funext t
  unfold macroPred
  change at2 formSubPR (at2 logicalAlphaRawPR (G (at2 jumpPR n a)) o) (pairN Z t)=_
  rw [jumpNorm n a o ha hA ht hi hx0 hx1]
  change at2 formSubPR (macroNorm (macroPred (predNorm o a)) (at1 logicalSizePR (predNorm o a)) o
    BeeperPA.Ordinal.Coding.Model.Canonical.jump (Fin.cases (pairN Z Z) (fun _=>numTerm n))) (pairN Z t)=_
  have hv := ((vFormIff _).mp ha.1).2
  have hp := logicalAlphaValidRaw o _ hv
  have hs : at2 safePR (predNorm o a) (pairN Z (pairN Z Z))≠Z := by
    rw [logicalAlphaSafeOutside o Z Z _ hv (Or.inl (leZ _))]
    exact Equations.nz _
  rw [macroNormRawSub _ o Z t hp (leZ _) (Or.inl rfl) hs]
  apply congrArg (macroNorm _ _ o BeeperPA.Ordinal.Coding.Model.Canonical.jump)
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · rw [Fin.cases_zero,Fin.cases_zero,PALogic.Spec.PA.NumericSyntax.Model.subVar,ite_eq_left rfl]
  · rw [Fin.cases_succ,Fin.cases_succ]
    exact termSubAbsent Z t _ (by rw [numeralHeight];exact Equations.nz _) (numeralNoVar _ _)

theorem jumpNormSize (n a o : M) (ha : VForm a) :
    at1 logicalSizePR (predNorm o (at2 jumpPR n a)) =
      macroSize (at1 logicalSizePR (predNorm o a)) BeeperPA.Ordinal.Coding.Model.Canonical.jump := by
  have hq : VForm (at2 jumpPR n a) := jumpGoalValid (.proj 0) (.proj 1) (v2 n a) (by rw [Equations.proj];exact ha)
  change at1 logicalSizePR (at2 logicalAlphaRawPR (G (at2 jumpPR n a)) o)=macroSize (at1 logicalSizePR (at2 logicalAlphaRawPR (G a) o)) _
  rw [logicalAlphaSize _ _ ((vFormIff _).mp hq).2,jumpSize n a ha,logicalAlphaSize _ _ ((vFormIff _).mp ha).2]

theorem baseNormEq (a o : M) (ha : OnlyZero a)
    (hA : G a<ₚo) (hb : baseTemplateM a<ₚo) (hg : goalTemplateM a<ₚo)
    (hx : varName (va a) 1<ₚo) :
    at2 logicalAlphaRawPR (G (at1 (baseForm (.proj 0)) a)) o =
      at2 logicalAlphaRawPR (G (at2 goalPR Z a)) o := by
  rw [baseNorm a o ha.1 hA hb,goalNorm Z a o ha.1 hA hg hx]

theorem stepRightNormEq (j a o : M) (ha : OnlyZero a) (hA : G a<ₚo)
    (ht : macroAllM stepBodyMacro a<ₚo) (hg : goalTemplateM a<ₚo)
    (hx : varName (va a) 1<ₚo) :
    at2 logicalAlphaRawPR (G (at2 (impRight' (stepForm (.proj 0) (.proj 1))) j a)) o=
      at2 logicalAlphaRawPR (G (at2 goalPR (S j) a)) o := by
  rw [(stepPartsNorm j a o ha.1 hA ht).2,goalNorm (S j) a o ha.1 hA hg hx]
  unfold stepRightMacro
  rw [macroNormSubst]
  apply congrArg (macroNorm _ _ o ti)
  funext i
  exact (numeralRawSucc j).symm

theorem stepLeftNormEq (j a o : M) (ha : OnlyZero a)
    (hA : G a<ₚo) (ht : macroAllM stepBodyMacro a<ₚo)
    (hj : jumpTemplateM a<ₚo) (hi : jumpIntermediateM (S j) a<ₚo)
    (hx0 : varName (va a) 0<ₚo) (hx1 : varName (va a) 1<ₚo)
    (hQ : G (at2 jumpPR (S j) a)<ₚo)
    (hg : goalTemplateM (at2 jumpPR (S j) a)<ₚo)
    (hxQ : varName (va (at2 jumpPR (S j) a)) 1<ₚo) :
    at2 logicalAlphaRawPR (G (at2 goalPR j (at2 jumpPR (S j) a))) o=
      at2 logicalAlphaRawPR (G (at2 (impLeft (stepForm (.proj 0) (.proj 1))) j a)) o := by
  have hQv : VForm (at2 jumpPR (S j) a) := jumpGoalValid (.proj 0) (.proj 1) (v2 (S j) a) (by rw [Equations.proj];exact ha.1)
  rw [goalNorm j _ o hQv hQ hg hxQ,(stepPartsNorm j a o ha.1 hA ht).1,stepLeftMacro,macroNormInsert]
  rw [jumpPredNorm (S j) a o ha hA hj hi hx0 hx1,jumpNormSize (S j) a o ha.1]
  apply congrArg (fun P=>macroNorm P _ o ti (fun _=>numTerm j))
  funext t
  apply congrArg (macroNorm _ _ o BeeperPA.Ordinal.Coding.Model.Canonical.jump)
  funext i
  refine Fin.cases rfl (fun l=>?_) i
  exact numeralRawSucc j

#print axioms jumpPredNorm
#print axioms stepLeftNormEq
#print axioms stepRightNormEq
end OrdinalAnalysis.PAReflection.Source
