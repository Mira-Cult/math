module

public import Ramsey.Selectivity
public import Mathlib.Data.Nat.Nth

/-!
# The natural-number thin-set consequence

An increasing enumeration here is indexed from zero.
-/

@[expose] public section

namespace Ramsey

/-- The successive gaps of the increasing enumeration tend to infinity. -/
def Thin (A : Set ℕ) : Prop :=
  A.Infinite ∧ Filter.Tendsto
    (fun n => Nat.nth (· ∈ A) (n + 1) - Nat.nth (· ∈ A) n) Filter.atTop Filter.atTop

/-- The thin member in the ordinary metric on ℕ. -/
theorem DistanceRamsey.thin {U : Ultrafilter ℕ} (hr : DistanceRamsey U)
    (hu : Nonprincipal U) : ∃ A ∈ U, Thin A := by
  obtain ⟨A, hA, hg⟩ := hr.growth hu (fun n => 2 * n)
  have ha : (Set.ofPred (· ∈ A)).Infinite := hu.infinite hA
  refine ⟨A, hA, ha, Filter.tendsto_atTop_mono ?_ (Filter.tendsto_id (α := ℕ))⟩
  intro n
  have h₁ : n ≤ Nat.nth (· ∈ A) n := (Nat.nth_strictMono ha).id_le n
  have h₂ : 2 * Nat.nth (· ∈ A) n < Nat.nth (· ∈ A) (n + 1) :=
    hg _ (Nat.nth_mem_of_infinite ha n) _ (Nat.nth_mem_of_infinite ha (n + 1))
      (Nat.nth_strictMono ha (Nat.lt_succ_self n))
  change n ≤ Nat.nth (· ∈ A) (n + 1) - Nat.nth (· ∈ A) n
  omega

end Ramsey
