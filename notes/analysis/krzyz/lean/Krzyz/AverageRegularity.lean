module

public import Krzyz.Minimum
public import Krzyz.Primitive

/-! # Global continuity and interior differentiation for the averages of §5 -/

open Set MeasureTheory
@[expose] public section
noncomputable section
namespace Krzyz.Average

variable {l r x M : ℝ} {F : ℝ → ℝ}

/-- The average of any bounded continuous function is continuous on the full line. -/
theorem H_continuous (l r : ℝ) (hF : Continuous F) (hB : ∀ t, |F t| ≤ M) :
    Continuous (H l r F) :=
  H_continuous_of_mass (fun _ hy => (primitive_mass hy).2) hF hB

/-- Bounded continuous data give an interior differentiable average. -/
theorem H_differentiableAt (hF : Continuous F) (hB : ∀ t, |F t| ≤ M) (hx : x ∈ Ioo l r) :
    DifferentiableAt ℝ (H l r F) x :=
  H_differentiableAt_of_mass (fun _ hy => (primitive_mass hy).2) hF hB hx

/-- Averaging preserves a constant upper bound. -/
theorem H_le (l r : ℝ) (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
    {c : ℝ} (hc : ∀ t, F t ≤ c) (x : ℝ) : H l r F x ≤ c :=
  H_le_of_mass (fun _ hy => (primitive_mass hy).2) hF hB hc x

/-- The sharp interior bound used at a negative minimum in a model gap. -/
theorem abs_deriv_H_le (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
    (h1 : ∀ t, F t ≤ 1) (hx : x ∈ Ioo l r) :
    |deriv (H l r F) x| ≤ (1 / (x - l) + 1 / (r - x)) / 2 * (1 - H l r F x) :=
  abs_deriv_H_le_of_mass (fun _ hy => (primitive_mass hy).2) hF hB h1 hx

variable {ψ : ℝ → ℝ}

/-- Existence of an interior local minimum witnessing any failure of the comparison. -/
theorem exists_negative_min_of_failure (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
    (hψ : Continuous ψ) (hp : ∀ y, 0 ≤ ψ y) (hneg : F x + ψ x - H l r F x < 0) :
    ∃ z ∈ Ioo l r, F z + ψ z - H l r F z < 0 ∧
      IsLocalMin (fun y => F y + ψ y - H l r F y) z :=
  exists_negative_min (fun _ hy => (primitive_mass hy).2) hF hB hψ hp hneg

open Filter Topology Real in
/-- The short-side obstruction following a negative minimum in the reduced gap. -/
theorem short_side_of_gap_failure (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
    (h1 : ∀ t, F t ≤ 1) (hx : x ∈ Ioo l r) (hgap : x ∈ Ioc (1 + π / 2) π)
    (hψ : ∀ᶠ y in 𝓝 x, ψ y = 0) (hcos : ∀ᶠ y in 𝓝 x, F y = -cos y)
    (hneg : F x + ψ x - H l r F x < 0)
    (hmin : IsLocalMin (fun y => F y + ψ y - H l r F y) x) :
    min (x - l) (r - x) < 3 / 10 :=
  short_side_of_gap_min (fun _ hy => (primitive_mass hy).2) hF hB h1 hx hgap hψ hcos hneg hmin

end Krzyz.Average
