module

public import Krzyz.Parameter
public import Krzyz.Moving

/-!
# Real paths through a perturbed maximizer

Work with the absolute value on the compact domain. At a maximizer a
single choice of the unit multiplier makes its value equal to minus the
real part. This real objective is bounded by the norm at every other
point of every path.
-/

open Complex Set Filter Topology
@[expose] public section
noncomputable section
namespace Krzyz.Trace

variable {n N : ℕ} {L δ : ℝ} {v : Fin N → ℂ} {m : Fin N → ℝ} {ξ : ℂ}

def shift (p : Params N) (d : Direction N) (t : ℝ) : Params N :=
  (fun j => moving (p.1 j) (d.b j) t, fun j => p.2 j + t * d.u j)

lemma turn_unit (t b : ℝ) : ‖exp (I * t * b)‖ = 1 := by
  rw [norm_exp]
  simp [mul_re]

lemma feasible {p : Params N} (hv : ∀ j, ‖p.1 j‖ = 1) (hm : ∀ j, 0 < p.2 j)
    (hL : ∑ j, p.2 j < L) (d : Direction N) :
    ∀ᶠ t in 𝓝 (0 : ℝ), shift p d t ∈ domain N L := by
  have hi : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, 0 < p.2 j + t * d.u j := by
    apply eventually_all.mpr
    intro j
    have hc : Continuous (fun t : ℝ => p.2 j + t * d.u j) := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hm j))
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∑ j, (p.2 j + t * d.u j) < L := by
    have hc : Continuous (fun t : ℝ => ∑ j, (p.2 j + t * d.u j)) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hL))
  filter_upwards [hi, hs] with t ht hl
  refine ⟨fun j => ?_, fun j => (ht j).le, hl.le⟩
  simp [shift, moving, turn_unit, hv]

lemma family_shift (ξ : ℂ) (p : Params N) (d : Direction N) (t : ℝ) :
    family ξ p.1 p.2 d t =
      atomFn (ξ * exp (I * t * d.c)) (shift p d t).1 (shift p d t).2 := by
  funext z
  simp only [atomFn, family, shift, moving, ofReal_add, ofReal_mul]

lemma supporting_phase (w : ℂ) : ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ -(ξ * w).re = ‖w‖ := by
  by_cases hw : w = 0
  · exact ⟨1, norm_one, by simp [hw]⟩
  refine ⟨-↑‖w‖ / w, ?_, ?_⟩
  · rw [norm_div, norm_neg, Complex.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hw)]
  · rw [div_mul_cancel₀ _ hw, neg_re, ofReal_re, neg_neg]

theorem path_max {p : Params N} (hp : IsMaxOn (perturbed n δ) (domain N L) p)
    (hv : ∀ j, ‖p.1 j‖ = 1) (hm : ∀ j, 0 < p.2 j) (hL : ∑ j, p.2 j < L) :
    ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ ∀ d : Direction N, IsLocalMax
      (fun t : ℝ => -(coeff n (family ξ p.1 p.2 d t)).re +
        δ * ∑ j, (p.2 j + t * d.u j - 1 / (n : ℝ)) ^ 2) 0 := by
  obtain ⟨ξ, hξ, hw⟩ := supporting_phase (coeff n (atomFn 1 p.1 p.2))
  refine ⟨ξ, hξ, fun d => ?_⟩
  filter_upwards [feasible hv hm hL d] with t ht
  rw [ofReal_zero, family_zero, atom_scale, hw]
  simp only [zero_mul, add_zero]
  apply le_trans _ (hp ht)
  apply add_le_add_left
  calc
    _ ≤ ‖coeff n (family ξ p.1 p.2 d t)‖ :=
      (neg_le_abs _).trans (abs_re_le_norm _)
    _ = gain n (shift p d t) := by
      rw [family_shift, atom_scale, norm_mul, norm_mul, hξ, turn_unit, one_mul, one_mul]
      rfl

end Krzyz.Trace
