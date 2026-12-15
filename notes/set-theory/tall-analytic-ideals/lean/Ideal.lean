module

public import Ideal.Pairs
public import Ideal.Path
public import Ideal.Transition

/-! # No tall Borel ideal is Ramsey on every positive set

A continuous parametrization already suffices for the obstruction. Thus
the nonexistence applies to analytic ideals, including Borel ideals under
characteristic-function coding. No definability of the coideal is assumed.
-/

@[expose] public section

open Set
namespace TallIdeal

/-- The finite reservoir covers force a positive path, although every
path in the witness construction has small output. -/
theorem not_ramsey_of_param {I : Set (Set ℕ)} (hI : Law I) (ht : Tall I)
    (p : Param I) : ¬ Ramsey I := by
  intro hr
  obtain ⟨b, a, hb, _, ha, hs⟩ := positivePath hI hr State.R State.Step
    (State.root hI p) rfl (fun b => b.transitions ht hr)
  exact ha (State.path_small b a hb hs)

/-- Stronger analytic form of nonexistence. -/
theorem noTallAnalyticRamsey :
    ¬ ∃ I : Set (Set ℕ), Law I ∧ Tall I ∧ MeasureTheory.AnalyticSet (codes I) ∧ Ramsey I := by
  rintro ⟨I, hI, ht, ha, hr⟩
  obtain ⟨p⟩ := param_exists hI ha
  exact not_ramsey_of_param hI ht p hr

/-- The measurable space on binary sequences is the Borel
sigma algebra for the product topology of the discrete two-point space. -/
theorem noTallBorelRamsey :
    ¬ ∃ I : Set (Set ℕ), Law I ∧ Tall I ∧ MeasurableSet (codes I) ∧ Ramsey I := by
  rintro ⟨I, hI, ht, hb, hr⟩
  exact noTallAnalyticRamsey ⟨I, hI, ht, codes_analytic hb, hr⟩

/-- The statement with all ideal laws expanded, explicit product Borel
sigma algebra and colors defined precisely on two-element subsets. -/
theorem noTallBorelPairRamsey :
    ¬ ∃ I : Set (Set ℕ), univ ∉ I ∧
      (∀ s t : Set ℕ, s ⊆ t → t ∈ I → s ∈ I) ∧
      (∀ s t : Set ℕ, s ∈ I → t ∈ I → s ∪ t ∈ I) ∧
      (∀ s : Set ℕ, s.Finite → s ∈ I) ∧
      (∀ s : Set ℕ, s.Infinite → ∃ t ⊆ s, t.Infinite ∧ t ∈ I) ∧
      @MeasurableSet (ℕ → Bool) (borel _) {x | {i | x i = true} ∈ I} ∧
      PairRamsey I := by
  rintro ⟨I, hp, hl, hu, hf, ht, hb, hr⟩
  rw [← show (inferInstance : MeasurableSpace (ℕ → Bool)) = borel _
    from BorelSpace.measurable_eq] at hb
  exact noTallBorelRamsey ⟨I, ⟨hp, fun {_ _} => hl _ _, fun {_ _} => hu _ _,
    fun {_} => hf _⟩, ht, hb, pairRamsey_iff.mp hr⟩

end TallIdeal
