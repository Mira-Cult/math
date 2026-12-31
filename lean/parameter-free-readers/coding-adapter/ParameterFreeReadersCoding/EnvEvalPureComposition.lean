import ParameterFreeReadersCoding.EnvEvalPure
import ParameterFreeReadersCoding.ProofSafetyComposition
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace ParameterFreeReaders.Buchholz.ID.ND.LookupEquiv
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives)
variable {B : Bank} {truth : Nat→List Nat→Bool} {xs : List Nat} {e : NTerm} {σ : Nat→NTerm} {P Q : Formula}

theorem lookupProofCast_allowed {Γ : Sequent} {P Q : Formula} (d : Derives B truth Γ P) (h : P=Q)
    (allow : Nat→Bool) (hd : d.leastAllowed allow=true) : (lookupProofCast d h).leastAllowed allow=true := by
  cases h; exact hd

theorem applyForward_allowed (h : LookupEquiv B truth xs e σ P Q) {Γ : Sequent}
    (hp : Derives B truth Γ P) (hr : ∀ i∈xs,Derives B truth Γ (lookup e σ i))
    (allow : Nat→Bool) (ha : h.allowed allow) (hp' : hp.leastAllowed allow=true)
    (hr' : ∀ i hi,(hr i hi).leastAllowed allow=true) :
    (h.applyForward hp hr).leastAllowed allow=true := by
  unfold LookupEquiv.applyForward
  apply Candidates.useSequent_safe
  · exact ha.1
  · intro a hm
    split
    · subst a; exact hp'
    · apply lookupProofCast_allowed
      apply hr'

theorem applyBackward_allowed (h : LookupEquiv B truth xs e σ P Q) {Γ : Sequent}
    (hp : Derives B truth Γ Q) (hr : ∀ i∈xs,Derives B truth Γ (lookup e σ i))
    (allow : Nat→Bool) (ha : h.allowed allow) (hp' : hp.leastAllowed allow=true)
    (hr' : ∀ i hi,(hr i hi).leastAllowed allow=true) :
    (h.applyBackward hp hr).leastAllowed allow=true := by
  unfold LookupEquiv.applyBackward
  apply Candidates.useSequent_safe
  · exact ha.2
  · intro a hm
    split
    · subst a; exact hp'
    · apply lookupProofCast_allowed
      apply hr'

#print axioms applyForward_allowed
#print axioms applyBackward_allowed
end ParameterFreeReaders.Buchholz.ID.ND.LookupEquiv
