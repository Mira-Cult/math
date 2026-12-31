import PAStockImport
import PAStockTransport
import ModeAcaFirstControl

/-! A literal imported source proof, exact checker and actual dependent
compiler control. The comparator is zero (a malformed linear order,
but a useful total failure-reader fixture), not a cofinality witness. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
namespace PAStock

open Subclock.FiniteType.Extract
open Z3Source
abbrev fixture := FirstControl.submitted

def decodedFixture (p : Pf) (ok : (Proof.importChecked p).isSome = true) :
    { q : Proof // q.raw = p } :=
  match h : Proof.importChecked p with
  | some q => ⟨q,Proof.import_exact h⟩
  | none => False.elim (by simp [h] at ok)

def decodedControl : { q : Proof // q.raw = fixture } :=
  decodedFixture fixture (by decide)

def control : SourceInput :=
  ⟨FirstControl.comparator,decodedControl.val⟩

theorem control_admitted : control.admitted := by
  change Z3Source.infer [0,2] decodedControl.val.raw = some (firstOrderSentence FirstControl.comparator)
  rw [decodedControl.property]
  exact FirstControl.accepted.2

theorem control_compiles : (transportedCompiler.compile control).isSome = true :=
  (transported_exact control).mpr control_admitted

def controlCap := decodedControl.val.cap 0 2
#eval controlCap
#eval (Proof.importChecked fixture).isSome
example : controlCap = 0 := by decide

def fixtureOne := FirstControl.wrapInd FirstControl.piTwoBody
def fixtureTwo := FirstControl.wrapInd FirstControl.piThreeCollected.val.raw
def decodedOne := decodedFixture fixtureOne (by decide)
def decodedTwo := decodedFixture fixtureTwo (by decide)

def controlOne : SourceInput := ⟨FirstControl.comparator,decodedOne.val⟩
def controlTwo : SourceInput := ⟨FirstControl.comparator,decodedTwo.val⟩

theorem controlOne_admitted : controlOne.admitted := by
  change Z3Source.infer [0,2] decodedOne.val.raw = some (firstOrderSentence FirstControl.comparator)
  rw [decodedOne.property]
  exact FirstControl.acceptedPi.2

theorem controlTwo_admitted : controlTwo.admitted := by
  change Z3Source.infer [0,2] decodedTwo.val.raw = some (firstOrderSentence FirstControl.comparator)
  rw [decodedTwo.property]
  decide

theorem controlOne_compiles : (transportedCompiler.compile controlOne).isSome = true :=
  (transported_exact controlOne).mpr controlOne_admitted

theorem controlTwo_compiles : (transportedCompiler.compile controlTwo).isSome = true :=
  (transported_exact controlTwo).mpr controlTwo_admitted

example : decodedOne.val.cap 0 2 = 1 := by decide
example : decodedTwo.val.cap 0 2 = 2 := by decide
#eval decodedOne.val.cap 0 2
#eval decodedTwo.val.cap 0 2

-- Reject genuinely non-first-order raw syntax at the import boundary.
example : Proof.importChecked (.comp .nat .bot) = none := by decide
example : Proof.importChecked (.id (.all .real .bot)) = none := by decide

-- An independently parsed source syntax tree need not be a legal proof.
def malformed : SourceInput := ⟨FirstControl.comparator,.botL⟩
theorem malformed_reject : (transportedCompiler.compile malformed).isSome = false := by
  have n : ¬ malformed.admitted := by
    change ¬ Input FirstControl.comparator (.botL : Proof)
    decide
  cases e : (transportedCompiler.compile malformed).isSome
  · rfl
  · exact False.elim (n ((transported_exact malformed).mp e))

#print axioms decodedControl
#print axioms control_admitted
#print axioms control_compiles
#print axioms controlOne_compiles
#print axioms controlTwo_compiles
#print axioms malformed_reject
end PAStock
