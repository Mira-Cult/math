import Std

namespace LaverGap

/-- A strict integer action is cofinal, without a separate cofinality axiom. -/
theorem nat_strict_cofinal (f : Nat → Nat)
    (hf : ∀ x y, x < y → f x < f y) :
    ∀ n, n ≤ f n := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    have h := hf n (n+1) (by omega)
    omega

/-- Distinct half-open bands indexed by a strictly increasing boundary sequence
    are disjoint. -/
theorem band_index_unique (b : Nat → Nat)
    (hb : ∀ i j, i < j → b i < b j)
    {i j z : Nat}
    (hi : b i ≤ z ∧ z < b (i+1))
    (hj : b j ≤ z ∧ z < b (j+1)) : i = j := by
  by_cases hij : i < j
  · have h : b (i+1) ≤ b j := by
      by_cases he : i+1 = j
      · rw [he]; exact Nat.le_refl _
      · exact Nat.le_of_lt (hb _ _ (by omega))
    omega
  · by_cases hji : j < i
    · have h : b (j+1) ≤ b i := by
        by_cases he : j+1 = i
        · rw [he]; exact Nat.le_refl _
        · exact Nat.le_of_lt (hb _ _ (by omega))
      omega
    · omega

def TailBands (b f : Nat → Nat) (A : Nat → Prop) (cut : Nat) : Prop :=
  ∀ x, cut ≤ f x → ∃ i, A i ∧ b i ≤ f x ∧ f x < b (i+1)

/-- A common good action cannot eventually lie in two almost-disjoint families
    of permitted bands. The hypotheses are only about rank actions. -/
theorem eventual_range_separation (b f g : Nat → Nat) (A B : Nat → Prop)
    (hb : ∀ i j, i < j → b i < b j)
    (hf : ∀ x y, x < y → f x < f y)
    (cutA cutB commonIndexCut : Nat)
    (ha : TailBands b f A cutA)
    (hB : TailBands b g B cutB)
    (hdisjoint : ∀ i, commonIndexCut ≤ i → A i → B i → False) :
    f ≠ g := by
  intro heq
  let x := max (max cutA cutB) (b commonIndexCut)
  have hx := nat_strict_cofinal f hf x
  have hxA : cutA ≤ x := by dsimp [x]; omega
  have hxB : cutB ≤ x := by dsimp [x]; omega
  have hxt : b commonIndexCut ≤ x := by dsimp [x]; omega
  have hA : cutA ≤ f x := Nat.le_trans hxA hx
  have hB' : cutB ≤ g x := by
    rw [← heq]
    exact Nat.le_trans hxB hx
  obtain ⟨i, hiA, hi, hi'⟩ := ha x hA
  obtain ⟨j, hjB, hj, hj'⟩ := hB x hB'
  rw [← heq] at hj hj'
  have hij := band_index_unique b hb ⟨hi, hi'⟩ ⟨hj, hj'⟩
  have hiCut : commonIndexCut ≤ i := by
    by_cases hlt : i < commonIndexCut
    · have hle : b (i+1) ≤ b commonIndexCut := by
        by_cases he : i+1 = commonIndexCut
        · rw [he]; exact Nat.le_refl _
        · exact Nat.le_of_lt (hb _ _ (by omega))
      omega
    · omega
  exact hdisjoint i hiCut hiA (hij.symm ▸ hjB)

#print axioms eventual_range_separation
end LaverGap
