import ParameterFreeReaders.BuchholzIDStandard
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID

/-- The actual G/I head does not inspect arithmetic truth, including
an external unary predicate's valuation. -/
theorem Proof.exposeTruthIndependent (B : Bank) (h : Proof)
    (truth truth' : Nat → List Nat → Bool) : h.expose B truth=h.expose B truth' := by
  induction h <;> simp [Proof.expose, *]

theorem Proof.headTruthIndependent (B : Bank) (h : Proof)
    (truth truth' : Nat → List Nat → Bool) : h.head B truth=h.head B truth' := by
  unfold Proof.head
  rw [h.exposeTruthIndependent B truth truth']

#print axioms Proof.exposeTruthIndependent
#print axioms Proof.headTruthIndependent
end ParameterFreeReaders.Buchholz.ID
