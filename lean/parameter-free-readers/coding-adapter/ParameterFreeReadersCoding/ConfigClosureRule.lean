import ParameterFreeReadersCoding.CandidateRuntimeCode
import ParameterFreeReadersCoding.HistoryVirtualClosure
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders.Numeric Aperture.Bridge
/-- The only ordinary ID rule required by the evaluator-specific
configuration clauses. Separating it from the bank's defining
operator allows a virtual predicate interpreted by the history cone. -/
abbrev ConfigClosureRule (B : Bank) (truth : Nat→List Nat→Bool) (i step : Nat) :=
  ∀ Γ u, StandardProof B truth ((configOperator i step).at u::Γ) →
    StandardProof B truth (.row i u true::Γ)

def ConfigClosureRule.fromEquality {B : Bank} {truth : Nat→List Nat→Bool} {i step : Nat}
    (hB : B.operator i=configOperator i step) (hi : i<B.operators.length) :
    ConfigClosureRule B truth i step :=
  fun Γ u d=>.closure Γ i u hi (by rw [hB]; exact d)

def ConfigClosureRule.fromProof {B : Bank} {truth : Nat→List Nat→Bool} {i step : Nat}
    (h : ∀ u,StandardProof B truth [.row i u true,((configOperator i step).at u).neg]) :
    ConfigClosureRule B truth i step := by
  intro Γ u d
  apply StandardProof.cut _ ((configOperator i step).at u)
  · exact .weaken (by simp [Sequent.Sub] <;> grind) d
  · exact .weaken (by simp [Sequent.Sub] <;> grind) (h u)

#print axioms ConfigClosureRule.fromProof
end ParameterFreeReaders.Buchholz.ID.Candidates
