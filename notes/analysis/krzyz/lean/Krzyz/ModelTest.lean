module

public import Krzyz.ProfileAbel
public import Krzyz.ProfileInverse
public import Krzyz.Realization
public import Krzyz.Weighted
public import Krzyz.ModelMean

/-!
# Supplying the test function for the interval comparison

Positivity of the Abel transform transfers to the weighted right tail.
This is the last sign required by the comparison theorem. The mean and
the identity on an arbitrary slit use the same model inverse.
-/

open Set MeasureTheory Real
@[expose] public section
noncomputable section
namespace Krzyz
namespace Profile
open Phase

variable {g : Graph atoms 1} (s : g.SlitData (-(π/2)) 0 (π/2) 0) {X : ℂ → ℂ}

theorem right_tail (hX : Abel.ModelInverse X) (htX : ∀ t : ℝ, X t = g.X₀ t) :
    Average.RightTail (L s) := by
  intro l r x hlx hx4 hxR hRr
  let p (t : ℝ) := L s t / (t + 4)
  have h4 : ∀ t ∈ Icc R r, t + 4 ≠ 0 := by
    intro t ht
    exact ne_of_gt (by linarith [ht.1, R_pos])
  have hp : ContinuousOn p (Icc R r) :=
    (L_continuous s).continuousOn.div (by fun_prop) h4
  have hB : ∀ u ∈ Ioc R r, 0 < AbelPrefix.transform p R u :=
    fun _ hu => abel_positive s hX htX (fun _ ht => X₀_gap g ht) hu.1
  have hpos := Weighted.tailWeight_integral_pos hlx hx4 hxR hRr
    (AbelPrefix.intervalIntegrable_div_sqrt_sub hRr.le hp)
    (fun _ ht => AbelPrefix.weighted_prefix_nonneg hRr hp hB ht) (hB r ⟨hRr, le_rfl⟩)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hRr.le]
  refine lt_of_lt_of_eq hpos (intervalIntegral.integral_congr ?_)
  rw [uIcc_of_le hRr.le]
  intro t ht
  have ht4 := h4 t ht
  have htl : 0 ≤ t - l := sub_nonneg.mpr ((hlx.trans hxR).le.trans ht.1)
  simp only [p, Weighted.tailWeight, Average.W, Real.sqrt_mul htl]
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

theorem test (hX : Abel.ModelInverse X) (htail : Average.RightTail (L s)) :
    Average.Test (fun t => ψ g t - Real.cos t) (ψ g) (L s) :=
  ⟨fun _ => rfl, ψ_continuous g, ψ_even g, ψ_periodic g, ψ_nonneg g,
    ψ_pos_iff_translated_interval g, L_odd s, fun _ ht => L_zero s ht, L_increasing s,
    fun ⦃_ _ _⦄ hx => primitive s hX.primary hX.bounds hx, htail⟩

theorem mean (hX : Abel.ModelInverse X) (htX : ∀ t : ℝ, X t = g.X₀ t) :
    (∫ t in (0 : ℝ)..2 * π, ψ g t - Real.cos t) = 2 * π / exp 1 := by
  have he := hX.sine_mean hX.bounds
  simp_rw [htX] at he
  exact he

end Profile

theorem period_construction (n : ℕ) : PeriodConstruction n := by
  let g := Phase.Graph.of_circle Profile.atoms (n := 1) le_rfl le_rfl Profile.slope_roots
  let s := g.slitData (Profile.central_arc g) (j := 0) (by simp [Profile.node_eq, Phase.lift])
  obtain ⟨X, hX, htX⟩ := Profile.exists_model_inverse g
  intro N hN
  exact period_of_test g (Profile.test s hX (Profile.right_tail s hX htX)) (Profile.mean hX htX) n hN

end Krzyz
