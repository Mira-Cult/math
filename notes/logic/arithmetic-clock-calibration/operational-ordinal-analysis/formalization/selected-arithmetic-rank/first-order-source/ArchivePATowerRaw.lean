import ArchivePARaw
import SelectedACAAdmission
import ModeAcaCompiler

/-! Actual cofinal first-order source proofs of the finite hereditary
tower comparators: the original graph-law endsequent and literal
arithmetic-only proof gate. -/
set_option autoImplicit false
namespace Subclock.FiniteType.Extract.PAFirstOrder
open OrdinalAnalysisAdaptersSelectedArithmeticSource436
open Subclock.FiniteType.Extract
open ArithmeticCalculusL2
open Z3Source (infer Pf)

theorem towerRawPA (j:Nat):
    ∃ pf:Pf,FirstOnly pf ∧ infer [0,2] pf=some (rawSentence (towerComparator j)) := by
  obtain ⟨pf,hg,he⟩:=SelectedArithmetic.towerOriginalAdmission j
  exact actualRawFirstOnly (towerComparator j) (admittedWO _ pf ⟨hg,he⟩)

#print axioms towerRawPA
end Subclock.FiniteType.Extract.PAFirstOrder
