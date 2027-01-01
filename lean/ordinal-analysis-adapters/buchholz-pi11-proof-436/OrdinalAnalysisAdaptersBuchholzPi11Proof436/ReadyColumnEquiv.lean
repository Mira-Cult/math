import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyWitnessColumns
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyWitnessStructural
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.PRA Aperture.PRA.Packed
open ParameterFreeReaders
open scoped Aperture.PRA.Packed
variable {B : Bank}
theorem numeralEqClauseReady (history : PR 2) (p : PR 3) (a b : Nat) (s : Bool)
    (h : decide (a=b)=s) : ClauseProof history p [.arith eqSymbol [.num a,.num b] s] := by
  cases s
  · apply clauseProofOfModel _ _ _ (by simp [Formula.arithmeticLiteral])
    intro M _ _ ν
    refine ⟨_,List.mem_cons_self,(eqAtomNegModel history p (.num a) (.num b) ν).mpr ?_⟩
    rw [numeralTermM,numeralTermM]
    intro he
    have he':a=b := numeralMInj a b he
    simp [he'] at h
  · apply clauseProofOfModel _ _ _ (by simp [Formula.arithmeticLiteral])
    intro M _ _ ν
    refine ⟨_,List.mem_cons_self,(eqAtomModel history p (.num a) (.num b) ν).mpr ?_⟩
    rw [numeralTermM,numeralTermM]
    have he : a=b := of_decide_eq_true h
    rw [he]
theorem numericEqProofReady {truth : Nat→List Nat→Bool} (history : PR 2) (p : PR 3) (a b : Nat) (s : Bool)
    (h : decide (a=b)=s) (ht : ∀ e : Nat→Nat,truth eqSymbol (([.num a,.num b]:List NTerm).map (NTerm.eval e))=s) :
    PRAReady history p (StandardProof.arithmetic (B:=B) (truth:=truth) eqSymbol [.num a,.num b] s ht) := by
  intro A hA
  simp only [StandardProof.atomicRoster,List.mem_singleton] at hA
  subst A
  exact numeralEqClauseReady history p a b s h
theorem columnEquiv_ready (history : PR 2) (p : PR 3) (A K F : Formula) (tag : Nat) (ht : tag<3) :
    (columnEquiv (B:=B) history p A K F tag ht).ready history p := by
  unfold columnEquiv
  apply instEquivTrans_ready
  · apply sliceFamilyEquiv_ready
  · constructor <;> intro x ρ <;>
      repeat' first
      | assumption
      | strip_ready_id
      | strip_ready_cast
      | apply numericEqProofReady
      | apply_proof_ready
      | apply_ready_assumption
      | apply numericEqProofReady
      | intro_ready_aux
      | singleton_roster_eq
      | split
      | rfl
      | simp [columnChosen,columnBodyInst,instColumnTemplate,Formula.neg_neg,Formula.neg_subst,Formula.neg_rename, *]
    all_goals first
      | omega
      | exact (columnBodyInst A K F (.num tag) x ρ).symm.trans (sliceFamilyEqReady (columnBody A K F) (.num tag) x ρ).symm
      | exact congrArg Formula.neg ((columnBodyInst A K F (.num tag) x ρ).symm.trans (sliceFamilyEqReady (columnBody A K F) (.num tag) x ρ).symm)
#print axioms columnEquiv_ready
end ParameterFreeReaders.Buchholz.ID.Candidates
