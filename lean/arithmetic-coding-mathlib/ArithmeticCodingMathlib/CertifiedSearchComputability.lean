import ArithmeticCoding.CertifiedSearch
import Mathlib.Computability.Partrec

/-! The numerical meaning of a certified terminating search. A proof of
termination does not supply any noncomputable data to the search. -/
set_option autoImplicit false
namespace Aperture.Code

theorem leastSearchComputable {α : Type*} [Primcodable α] {p : α → Nat → Bool}
    (hp : Computable₂ p) (h : ∀ x, ∃ n, p x n = true) :
    Computable (fun x => leastSearch (p x) (h x)) := by
  have hp' : Partrec₂ (fun x n => Part.some (p x n)) := hp
  apply (Partrec.rfind hp').of_eq_tot
  intro x
  apply Nat.mem_rfind.mpr
  obtain ⟨a,b⟩ := leastSearchCorrect (p x) (h x)
  exact ⟨by simpa using a.symm, fun {m} hm => by simpa using (b m hm).symm⟩

#print axioms leastSearchComputable
end Aperture.Code
