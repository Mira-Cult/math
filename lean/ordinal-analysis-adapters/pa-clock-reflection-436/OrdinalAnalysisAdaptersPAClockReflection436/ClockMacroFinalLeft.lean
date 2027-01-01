import OrdinalAnalysisAdaptersPAClockReflection436.ClockMacroFinalParts
import OrdinalAnalysisAdaptersPAClockReflection436.ClockMacroParity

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
open Aperture.PRA.LiteralDiagonal.Model.Final
open OrdinalAnalysis.PAReflection.Reverse
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]

abbrev missingTemplateM (n : M) := rawForm (va (dummyM n)) missingSource
abbrev missingIntermediateM (n : M) :=
  at2 formSubPR (missingTemplateM n) (pairN (varName (va (dummyM n)) 1) (numTerm n))

theorem missingRawCode (n : M) :
    G (at1 missingPR n)=at2 formSubPR (missingIntermediateM n) (pairN (varName (va (dummyM n)) 0) (pairN Z Z)) := by
  unfold missingPR missingGoal missingRaw at1
  rw [rawSubst]
  change at2 formSubPR (G (eval (instNumeralForm (one (PALogic.Schematic.Numeric.shifted 1) dummy)
    (one (formula missingSource) dummy) (.proj 0 : PR 1)) (va n)))
    (pairN (eval (one (PALogic.Schematic.Numeric.shifted 0) dummy) (va n)) (G (eval (mkVar .zero) (va n))))=_
  rw [instNumeralFormRaw,oneE,oneE,oneE,Equations.proj,rawVar,Equations.zero]
  rfl

theorem missingNorm (n o : M) (hA : G (dummyM n)<ₚo) (ht : missingTemplateM n<ₚo) (hi : missingIntermediateM n<ₚo)
    (hx0 : varName (va (dummyM n)) 0<ₚo) (hx1 : varName (va (dummyM n)) 1<ₚo) :
    at2 logicalAlphaRawPR (G (at1 missingPR n)) o=
      macroNorm (macroPred (predNorm o (dummyM n))) (at1 logicalSizePR (predNorm o (dummyM n))) o
        missing (Fin.cases (pairN Z Z) (fun _=>numTerm n)) := by
  rw [missingRawCode]
  let a := dummyM n
  have ha : OnlyZero a := dummyOnlyZero n
  have hv : VForm ((va a) 0) := ha.1
  have hvm := ((vFormIff _).mp (formulaValid (va a) hv missingSource)).2
  have hs : at2 safePR (missingTemplateM n) (pairN (varName (va a) 1) (numTerm n))≠Z := by
    rw [safeNumeral _ _ _ hvm];exact Equations.nz _
  have hr : at2 safePR (missingIntermediateM n) (pairN (varName (va a) 0) (pairN Z Z))≠Z := by
    rw [safeSubInvariant _ _ _ _ _ hvm,schemaZeroSafe (va a) ha missingSource _]
    exact Equations.nz _
  rw [schemaNormSpecializeTwo (va a) hv o hA missingSource ht 1 0 hx1 hx0 (numTerm n) (pairN Z Z)
    (by rw [numeralHeight];exact Equations.nz _) (by rw [termVar];exact Equations.nz _)
    hs hr hi (by decide) (numeralNoVar _ _)]
  unfold missingSource
  rw [macroNormCompileAt]
  · apply congrArg (macroNorm _ _ o missing)
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp only [twoArgs,Fin.cases_zero,PALogic.Schematic.Numeric.termEnv,envSet,ite_true]
    · simp only [twoArgs,Fin.cases_succ,PALogic.Schematic.Numeric.termEnv,envSet,show (1:Nat)≠0 by decide,ite_false,ite_true]
  · intro i j hj
    revert hj
    refine Fin.cases ?_ (fun l=>?_) i
    · simp [twoArgs,PALogic.Spec.PA.Term.vars];intro h;rw [h];decide
    · simp [twoArgs,PALogic.Spec.PA.Term.vars];intro h;rw [h]

theorem missingSize (n : M) :
    at1 logicalSizePR (G (at1 missingPR n))=
      macroSize (at1 logicalSizePR (G (dummyM n))) missing := by
  rw [missingRawCode]
  have hv := ((vFormIff _).mp (formulaValid (va (dummyM n)) (dummyValid (va n)) missingSource)).2
  have hi := formSubHeight (varName (va (dummyM n)) 1) (numTerm n) (by rw [numeralHeight];exact Equations.nz _) (missingTemplateM n) hv
  rw [logicalSizeSub _ _ _ hi,logicalSizeSub _ _ _ hv,schemaSizeActual (va (dummyM n)) (dummyValid (va n))]
  exact macroSizeCompileAt _ _ _ _

theorem missingPredNorm (n o : M) (hA : G (dummyM n)<ₚo) (ht : missingTemplateM n<ₚo) (hi : missingIntermediateM n<ₚo)
    (hx0 : varName (va (dummyM n)) 0<ₚo) (hx1 : varName (va (dummyM n)) 1<ₚo) :
    macroPred (predNorm o (at1 missingPR n)) =
      fun t=>macroNorm (macroPred (predNorm o (dummyM n))) (at1 logicalSizePR (predNorm o (dummyM n))) o
        missing (Fin.cases t (fun _=>numTerm n)) := by
  funext t
  unfold macroPred
  change at2 formSubPR (at2 logicalAlphaRawPR (G (at1 missingPR n)) o) (pairN Z t)=_
  rw [missingNorm n o hA ht hi hx0 hx1]
  change at2 formSubPR (macroNorm (macroPred (predNorm o (dummyM n))) (at1 logicalSizePR (predNorm o (dummyM n))) o
    missing (Fin.cases (pairN Z Z) (fun _=>numTerm n))) (pairN Z t)=_
  have hv : at1 formHeightPR (G (dummyM n))≠Z := ((vFormIff _).mp (dummyValid (va n))).2
  have hp : at1 formHeightPR (predNorm o (dummyM n))≠Z := logicalAlphaValidRaw o _ hv
  have hs : at2 safePR (predNorm o (dummyM n)) (pairN Z (pairN Z Z))≠Z := by
    change at2 safePR (at2 logicalAlphaRawPR (G (dummyM n)) o) (pairN Z (pairN Z Z))≠Z
    rw [logicalAlphaSafeOutside o Z Z _ hv (Or.inl (leZ _))]
    exact Equations.nz _
  rw [macroNormRawSub _ o Z t hp (leZ _) (Or.inl rfl) hs]
  apply congrArg (macroNorm _ _ o missing)
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · rw [Fin.cases_zero,Fin.cases_zero,PALogic.Spec.PA.NumericSyntax.Model.subVar,ite_eq_left rfl]
  · rw [Fin.cases_succ,Fin.cases_succ]
    exact termSubAbsent Z t _ (by rw [numeralHeight];exact Equations.nz _) (numeralNoVar _ _)

theorem missingNormSize (n o : M) :
    at1 logicalSizePR (predNorm o (at1 missingPR n))=
      macroSize (at1 logicalSizePR (predNorm o (dummyM n))) missing := by
  change at1 logicalSizePR (at2 logicalAlphaRawPR (G (at1 missingPR n)) o)=macroSize (at1 logicalSizePR (at2 logicalAlphaRawPR (G (dummyM n)) o)) _
  have hv : VForm (at1 missingPR n) := missingGoalValid (.proj 0) (va n)
  have hd : VForm (dummyM n) := dummyValid (va n)
  rw [logicalAlphaSize _ _ ((vFormIff _).mp hv).2,missingSize n,logicalAlphaSize _ _ ((vFormIff _).mp hd).2]

theorem finalLeftNormEq (n o : M)
    (hA : G (dummyM n)<ₚo) (ht : macroAllM finalBodyMacro (dummyM n)<ₚo)
    (hm : missingTemplateM n<ₚo) (hi : missingIntermediateM n<ₚo)
    (hx0 : varName (va (dummyM n)) 0<ₚo) (hx1 : varName (va (dummyM n)) 1<ₚo)
    (hQ : G (at1 missingPR n)<ₚo) (hg : goalTemplateM (at1 missingPR n)<ₚo)
    (hxQ : varName (va (at1 missingPR n)) 1<ₚo) :
    at2 logicalAlphaRawPR (G (at2 goalPR (S (S (S n))) (at1 missingPR n))) o=
      at2 logicalAlphaRawPR (G (at1 finalLeftPR n)) o := by
  have hv : VForm (at1 missingPR n) := missingGoalValid (.proj 0) (va n)
  rw [goalNorm (S (S (S n))) _ o hv hQ hg hxQ,
    (finalPartsNorm n o hA ht).1,finalLeftMacro,tiInput,macroNormInsert,macroNormSubst,
    missingPredNorm n o hA hm hi hx0 hx1,missingNormSize n o]
  congr 1
  funext i
  simp only [v,Arg.rawTerm,numeralRawSucc,Fin.cases_zero]

#print axioms missingNorm
#print axioms finalLeftNormEq
end OrdinalAnalysis.PAReflection.Source
