import OrdinalAnalysisAdaptersPAClockReflection436.StackFinalTemplate
import OrdinalAnalysisAdaptersPAClockReflection436.PredicateMacroCompileAt
import OrdinalAnalysisAdaptersPASchematic436.SchemaProofCompiler
import OrdinalAnalysisAdaptersPAModel436.PANumeralTuple
import OrdinalAnalysisAdaptersPAModel436.PALogicalAlphaTransport

/-! Numerical formulas and fixed proof-template instantiations for the
actual finite-cut ordinal argument. All program outputs use the original
canonical PA certificate ABI. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
namespace OrdinalAnalysis.PAReflection.Source
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.Certificate.NumericalCheck
open PALogic.Schematic.Numeric
open L2Logic.PredicateMacro
open BeeperPA.Ordinal.Coding.Model.Canonical
open Aperture.PRA.LiteralDiagonal.Model.Final
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type} [Ops M] [Model M] {k:Nat}

def twoArgs : Fin 2→PALogic.Spec.PA.Term := Fin.cases (.var 0) (fun _=>.var 1)
def oneArg : Fin 1→PALogic.Spec.PA.Term := fun _=>.var 1
def dummy : PR k := mkEq mkZero mkZero

def goal (n a:PR k) := mkSubst (one (formula (compileAt ti oneArg 2)) a)
  (one (shifted 1) a) (one numeralCanonical n)

def jumpRaw (n a:PR k) := mkSubst (mkSubst
  (one (formula (compileAt BeeperPA.Ordinal.Coding.Model.Canonical.jump twoArgs 2)) a)
  (one (shifted 1) a) (one numeralCanonical n))
  (one (shifted 0) a) (mkVar .zero)

/-- The new predicate preserves the low binder guard of its input. -/
def jumpGoal (n a:PR k) :=
  jumpRaw n a

def missingRaw (n:PR k) := mkSubst (mkSubst
  (one (formula (compileAt missing twoArgs 2)) (dummy : PR k))
  (one (shifted 1) (dummy : PR k)) (one numeralCanonical n))
  (one (shifted 0) (dummy : PR k)) (mkVar .zero)

def missingGoal (n:PR k) :=
  missingRaw n

/-- Three independently checkable finite schematic source proofs.
The numerical printer is executable when these proof objects are supplied. -/
structure Templates where
  baseProof : PALogic.Schematic.Derives (compile base Fin.elim0)
  stepProof : PALogic.Schematic.Derives (compile step Fin.elim0)
  finalProof : PALogic.Schematic.Derives (compile final Fin.elim0)

/-- Fixed witness selection supplies a default mathematical PR code;
it is separate from the executable compiler taking explicit data. -/
noncomputable def defaultTemplates : Templates :=
  ⟨Classical.choice baseProof,Classical.choice stepProof,Classical.choice finalProof⟩

def baseForm (a:PR k) := one (formula (compile base Fin.elim0)) a
def baseProofCode (d:Templates) (a:PR k) := one (proof d.baseProof) a
def stepAll (a:PR k) := one (formula (compile step Fin.elim0)) a
def stepAllCode (d:Templates) (a:PR k) := one (proof d.stepProof) a
def stepForm (j a:PR k) := instTopForm (stepAll a) j
def stepProofCode (d:Templates) (j a:PR k) := instTopProof (stepAllCode d a) (stepAll a) j

def finalAll : PR k := one (formula (compile final Fin.elim0)) (dummy : PR k)
def finalAllCode (d:Templates) : PR k := one (proof d.finalProof) (dummy : PR k)
def finalForm (n:PR k) := instTopForm finalAll n
def finalProofCode (d:Templates) (n:PR k) := instTopProof (finalAllCode d) finalAll n

theorem dummyValid (v:Fin k→M) : VForm (eval dummy v) := validEq _ _ _ (validZero _) (validZero _)

theorem goalValid (n a:PR k)(v:Fin k→M)(ha:VForm (eval a v)) : VForm (eval (goal n a) v) := by
  apply validSubst
  · rw [oneE];exact formulaValid _ ha _
  · rw [oneE];exact numeralValid _
theorem jumpRawValid (n a:PR k)(v:Fin k→M)(ha:VForm (eval a v)) : VForm (eval (jumpRaw n a) v) := by
  apply validSubst
  · apply validSubst
    · rw [oneE];exact formulaValid _ ha _
    · rw [oneE];exact numeralValid _
  · exact validVar _ _
theorem jumpGoalValid (n a:PR k)(v:Fin k→M)(ha:VForm (eval a v)) : VForm (eval (jumpGoal n a) v) :=
  jumpRawValid n a v ha

theorem missingRawValid (n:PR k)(v:Fin k→M) : VForm (eval (missingRaw n) v) := by
  apply validSubst
  · apply validSubst
    · rw [oneE];exact formulaValid _ (dummyValid v) _
    · rw [oneE];exact numeralValid _
  · exact validVar _ _
theorem missingGoalValid (n:PR k)(v:Fin k→M) : VForm (eval (missingGoal n) v) :=
  missingRawValid n v

theorem baseCodeValid (d:Templates) (a:PR k)(v:Fin k→M)(ha:VForm (eval a v)) :
    VProof (eval (baseProofCode d a) v) (eval (baseForm a) v) := by
  unfold baseProofCode baseForm
  rw [oneE,oneE]
  exact checkedInstance _ d.baseProof _ ha

theorem stepCodeValid (d:Templates) (j a:PR k)(v:Fin k→M)(ha:VForm (eval a v)) :
    VProof (eval (stepProofCode d j a) v) (eval (stepForm j a) v) := by
  apply instTopValid
  · unfold stepAllCode stepAll
    rw [oneE,oneE]
    exact checkedInstance _ d.stepProof _ ha
  · unfold stepAll
    rw [oneE]
    change F (G (eval (formula (.all0 _ _)) (push (eval a v) Fin.elim0)))=lit 5
    rw [formula,rawAll,fstPair]

theorem finalCodeValid (d:Templates) (n:PR k)(v:Fin k→M) :
    VProof (eval (finalProofCode d n) v) (eval (finalForm n) v) := by
  apply instTopValid
  · unfold finalAllCode finalAll
    rw [oneE,oneE]
    exact checkedInstance _ d.finalProof _ (dummyValid v)
  · unfold finalAll
    rw [oneE]
    change F (G (eval (formula (.all0 _ _)) (push (eval (dummy : PR k) v) Fin.elim0)))=lit 5
    rw [formula,rawAll,fstPair]

#print axioms baseCodeValid
#print axioms stepCodeValid
#print axioms finalCodeValid
end OrdinalAnalysis.PAReflection.Source
