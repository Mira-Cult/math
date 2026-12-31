import ParameterFreeReadersCoding.ProofSafetyPR
import ParameterFreeReaders.BuchholzIDEquality
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ParameterFreeReaders.Buchholz.ID
variable {B : Bank} {truth : Nat→List Nat→Bool}
attribute [local simp] Formula.shiftParams_at_var
derive_safety StandardProof.atomicTransport
attribute [simp] StandardProof.atomicTransport_safe
theorem StandardProof.transport_safe (A : Formula) (Γ : Sequent)
    (hΓ : ∀ p∈Γ,p.arithmeticLiteral) (f g : Nat→NTerm)
    (he : EqualUnder truth Γ f g) (allow : Nat→Bool) :
    (StandardProof.transport (B:=B) A Γ hΓ f g he).leastAllowed allow=true := by
  induction A generalizing Γ f g with
  | arith | row=>simp only [StandardProof.transport]; apply StandardProof.atomicTransport_safe
  | conj a b ih₁ ih₂ | disj a b ih₁ ih₂=>
    simp [StandardProof.transport,StandardProof.leastAllowed, *]
    all_goals repeat' first | assumption | strip_proof_cast | apply ih₁ | apply ih₂ | constructor | simp [StandardProof.leastAllowed, *]
  | all a ih | ex a ih=>
    simp [StandardProof.transport,StandardProof.leastAllowed, *]
    all_goals repeat' first | assumption | strip_proof_cast | apply ih | constructor | simp [*]
attribute [simp] StandardProof.transport_safe
derive_safety StandardProof.equalityTransport
attribute [simp] StandardProof.equalityTransport_safe
#print axioms StandardProof.transport_safe
end ParameterFreeReaders.Buchholz.ID
