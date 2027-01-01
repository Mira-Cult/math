import OrdinalAnalysisAdaptersPAClockReflection436.MacroAlphaInsert
import OrdinalAnalysisAdaptersPASchematic436.SchemaAlphaSpecialize

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
namespace L2Logic.PredicateMacro
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Schematic.Numeric
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]

def macroPred (a : M) (t : M) : M := at2 formSubPR a (pairN Z t)
def macroTermEnv {n : Nat} (xs : Fin n→M) (i : Nat) : M :=
  if h : i<n then xs ⟨i,h⟩ else pairN (lit 1) Z
theorem macroTermEnvEq {n : Nat} (xs : Fin n→M) (i : Fin n) :
    macroTermEnv xs i.val=xs i := by unfold macroTermEnv; rw [dite_eq_left i.isLt]

theorem macroNormRawSub {n : Nat} (a o x t : M) (ha : at1 formHeightPR a≠Z)
    (hx : x≤ₚo) (hf : x=Z ∨ at2 freePR a x=Z)
    (hs : at2 safePR a (pairN Z (pairN Z x))≠Z) (r : Macro n) (xs : Fin n→M) :
    at2 formSubPR (macroNorm (macroPred a) (at1 logicalSizePR a) o r xs) (pairN x t) =
      macroNorm (macroPred a) (at1 logicalSizePR a) o r (fun i=>at2 termSubPR (xs i) (pairN x t)) := by
  let ts : Fin n→NTerm := fun i=>.var i.val
  let E := macroTermEnv xs
  have e : (fun i=>termEnv E (ts i))=xs := by
    funext i
    exact macroTermEnvEq xs i
  have e' : (fun i=>termEnv (fun j=>at2 termSubPR (E j) (pairN x t)) (ts i))=
    (fun i=>at2 termSubPR (xs i) (pairN x t)) := by
    funext i
    change at2 termSubPR (E i.val) (pairN x t)=_
    rw [show E i.val=xs i from macroTermEnvEq xs i]
  have h := schemaNormSub a o x t ha hx hf hs (compile r ts) E
  rw [macroNormCompile,macroNormCompile,e,e'] at h
  exact h

#print axioms macroNormRawSub
end L2Logic.PredicateMacro
