import OrdinalAnalysisAdaptersPAClockReflection436.MacroAlphaSpecialize
import OrdinalAnalysisAdaptersPAClockReflection436.ClockPredicateGuards
import OrdinalAnalysisAdaptersPAClockReflection436.ClockProofFinal

/-! Exact actual finite-clock source formula readback into the
canonical macro interpreter. The common normalization namespace is
supplied explicitly above the finite source templates. -/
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

abbrev va (a : M) : Fin 1→M := push a Fin.elim0
abbrev v2 (n a : M) : Fin 2→M := push n (push a Fin.elim0)
def goalSource := compileAt ti oneArg 2
def jumpSource := compileAt BeeperPA.Ordinal.Coding.Model.Canonical.jump twoArgs 2
def missingSource := compileAt missing twoArgs 2

abbrev predNorm (o a : M) := at2 logicalAlphaRawPR (G a) o
abbrev numTerm (n : M) := at1 numeralRaw n
abbrev goalTemplateM (a : M) := rawForm (va a) goalSource
abbrev jumpTemplateM (a : M) := rawForm (va a) jumpSource
abbrev jumpIntermediateM (n a : M) :=
  at2 formSubPR (jumpTemplateM a) (pairN (varName (va a) 1) (numTerm n))

theorem goalRaw (n a : M) :
    G (at2 goalPR n a)=at2 formSubPR (goalTemplateM a) (pairN (varName (va a) 1) (numTerm n)) := by
  unfold goalPR goal at2
  change G (eval (instNumeralForm (one (PALogic.Schematic.Numeric.shifted 1) (.proj 1 : PR 2)) (one (formula goalSource) (.proj 1 : PR 2)) (.proj 0 : PR 2)) (v2 n a))=_
  rw [instNumeralFormRaw,oneE,oneE,Equations.proj,Equations.proj]
  rfl

theorem jumpRawCode (n a : M) :
    G (at2 jumpPR n a)=at2 formSubPR (jumpIntermediateM n a) (pairN (varName (va a) 0) (pairN Z Z)) := by
  unfold jumpPR jumpGoal jumpRaw at2
  rw [rawSubst]
  change at2 formSubPR (G (eval (instNumeralForm (one (PALogic.Schematic.Numeric.shifted 1) (.proj 1 : PR 2)) (one (formula jumpSource) (.proj 1 : PR 2)) (.proj 0 : PR 2)) (v2 n a)))
    (pairN (eval (one (PALogic.Schematic.Numeric.shifted 0) (.proj 1 : PR 2)) (v2 n a)) (G (eval (mkVar .zero) (v2 n a))))=_
  rw [instNumeralFormRaw,oneE,oneE,oneE,Equations.proj,Equations.proj,rawVar,Equations.zero]
  rfl

theorem goalNorm (n a o : M) (ha : VForm a)
    (hA : G a<ₚo) (ht : goalTemplateM a<ₚo) (hx : varName (va a) 1<ₚo) :
    at2 logicalAlphaRawPR (G (at2 goalPR n a)) o=
      macroNorm (macroPred (predNorm o a)) (at1 logicalSizePR (predNorm o a)) o ti (fun _=>numTerm n) := by
  rw [goalRaw]
  have h := schemaNormSpecialize (va a) (show VForm ((va a) 0) from ha) o hA goalSource ht 1 hx (numTerm n)
    (by rw [numeralHeight];exact Equations.nz _)
    (by rw [safeNumeral _ _ _ ((vFormIff _).mp (formulaValid (va a) (show VForm ((va a) 0) from ha) goalSource)).2];exact Equations.nz _)
  rw [h]
  unfold goalSource
  rw [macroNormCompileAt]
  · apply congrArg (macroNorm _ _ _ ti)
    funext i
    simp only [oneArg,PALogic.Schematic.Numeric.termEnv,envSet,ite_true]
  · intro i j hj
    simp [oneArg,PALogic.Spec.PA.Term.vars] at hj
    rw [hj];decide

theorem jumpNorm (n a o : M) (ha : OnlyZero a)
    (hA : G a<ₚo) (ht : jumpTemplateM a<ₚo) (hi : jumpIntermediateM n a<ₚo)
    (hx0 : varName (va a) 0<ₚo) (hx1 : varName (va a) 1<ₚo) :
    at2 logicalAlphaRawPR (G (at2 jumpPR n a)) o=
      macroNorm (macroPred (predNorm o a)) (at1 logicalSizePR (predNorm o a)) o
        BeeperPA.Ordinal.Coding.Model.Canonical.jump (Fin.cases (pairN Z Z) (fun _=>numTerm n)) := by
  rw [jumpRawCode]
  have hv : VForm ((va a) 0) := ha.1
  have hvj := ((vFormIff _).mp (formulaValid (va a) hv jumpSource)).2
  have hs : at2 safePR (jumpTemplateM a) (pairN (varName (va a) 1) (numTerm n))≠Z := by
    rw [safeNumeral _ _ _ hvj];exact Equations.nz _
  have hr : at2 safePR (jumpIntermediateM n a) (pairN (varName (va a) 0) (pairN Z Z))≠Z := by
    rw [safeSubInvariant _ _ _ _ _ hvj,schemaZeroSafe (va a) ha jumpSource _]
    exact Equations.nz _
  rw [schemaNormSpecializeTwo (va a) hv o hA jumpSource ht 1 0 hx1 hx0 (numTerm n) (pairN Z Z)
    (by rw [numeralHeight];exact Equations.nz _) (by rw [termVar];exact Equations.nz _)
    hs hr hi (by decide) (numeralNoVar _ _)]
  unfold jumpSource
  rw [macroNormCompileAt]
  · apply congrArg (macroNorm _ _ o BeeperPA.Ordinal.Coding.Model.Canonical.jump)
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp only [twoArgs,Fin.cases_zero,PALogic.Schematic.Numeric.termEnv,envSet,ite_true]
    · simp only [twoArgs,Fin.cases_succ,PALogic.Schematic.Numeric.termEnv,envSet,show (1:Nat)≠0 by decide,ite_false,ite_true]
  · intro i j hj
    revert hj
    refine Fin.cases ?_ (fun l=>?_) i
    · simp [twoArgs,PALogic.Spec.PA.Term.vars];intro h;rw [h];decide
    · simp [twoArgs,PALogic.Spec.PA.Term.vars];intro h;rw [h]

theorem jumpSize (n a : M) (ha : VForm a) :
    at1 logicalSizePR (G (at2 jumpPR n a))=
      macroSize (at1 logicalSizePR (G a)) BeeperPA.Ordinal.Coding.Model.Canonical.jump := by
  rw [jumpRawCode]
  have hv := ((vFormIff _).mp (formulaValid (va a) (show VForm ((va a) 0) from ha) jumpSource)).2
  have hi := formSubHeight (varName (va a) 1) (numTerm n) (by rw [numeralHeight];exact Equations.nz _) (jumpTemplateM a) hv
  rw [logicalSizeSub _ _ _ hi,logicalSizeSub _ _ _ hv,schemaSizeActual (va a) (show VForm ((va a) 0) from ha)]
  exact macroSizeCompileAt _ _ _ _

#print axioms goalNorm
#print axioms jumpNorm
#print axioms jumpSize
end OrdinalAnalysis.PAReflection.Source
