module

public import Krzyz.Support
public import Krzyz.Rotating
public import Krzyz.Perturb

/-!
# A compact parameter space for the perturbation

We maximize the norm of the coefficient directly. For each configuration
multiplying the function by a phase can make the coefficient real and
nonpositive, without changing either the mass vector or the norm.
-/

open Set Filter Topology Complex
@[expose] public section
noncomputable section
namespace Krzyz.Trace

abbrev Params (N : ℕ) := (Fin N → ℂ) × (Fin N → ℝ)

def domain (N : ℕ) (L : ℝ) : Set (Params N) :=
  {p | (∀ j, ‖p.1 j‖ = 1) ∧ (∀ j, 0 ≤ p.2 j) ∧ (∑ j, p.2 j) ≤ L}

variable {n N : ℕ} {L δ : ℝ} {v : Fin N → ℂ} {m : Fin N → ℝ} {f : ℂ → ℂ}

theorem compact_domain (N : ℕ) (L : ℝ) : IsCompact (domain N L) := by
  have h1 : IsCompact (univ.pi (fun _ : Fin N => Metric.sphere (0 : ℂ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_sphere _ _)
  have h2 : IsCompact (univ.pi (fun _ : Fin N => Icc 0 L)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  apply (h1.prod h2).of_isClosed_subset
  · have h₁ : IsClosed {p : Params N | ∀ j, ‖p.1 j‖ = 1} := by
      rw [ofPred_forall]
      exact isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const
    have h₂ : IsClosed {p : Params N | ∀ j, 0 ≤ p.2 j} := by
      rw [ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop)
    have h₃ : IsClosed {p : Params N | (∑ j, p.2 j) ≤ L} :=
      isClosed_le (by fun_prop) continuous_const
    exact h₁.inter (h₂.inter h₃)
  · rintro p ⟨hv, hm, hL⟩
    have hle (j : Fin N) : p.2 j ≤ L :=
      (Finset.single_le_sum (fun i _ => hm i) (Finset.mem_univ j)).trans hL
    exact ⟨fun j _ => by simpa only [Metric.mem_sphere, dist_zero_right] using hv j,
      fun j _ => ⟨hm j, hle j⟩⟩

def gain (n : ℕ) (p : Params N) : ℝ := ‖coeff n (atomFn 1 p.1 p.2)‖

def deviation (n : ℕ) (p : Params N) : ℝ := ∑ j, (p.2 j - 1 / (n : ℝ)) ^ 2

def perturbed (n : ℕ) (δ : ℝ) (p : Params N) : ℝ := gain n p + δ * deviation n p

lemma continuous_deviation (n N : ℕ) : Continuous (deviation (N := N) n) := by
  unfold deviation
  fun_prop

lemma gain_of_representation (a : Atoms N f) (n : ℕ) :
    gain n (a.node, a.mass) = ‖coeff n f‖ := by
  have he : atomFn 1 a.node a.mass =ᶠ[𝓝 0] f := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    rw [a.repr z hz, atomFn, one_mul]
    rfl
  simp only [gain, coeff, he.iteratedDeriv_eq n]

lemma gain_zero (hn : 1 ≤ n) (v : Fin N → ℂ) :
    gain n (v, 0) = 0 := by
  have he : atomFn 1 v 0 = fun _ => 1 := by funext z; simp [atomFn]
  simp [gain, he, coeff, iteratedDeriv_const, Nat.ne_of_gt hn]

lemma atom_scale (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) (n : ℕ) :
    coeff n (atomFn ξ v m) = ξ * coeff n (atomFn 1 v m) := by
  rw [← coeff_const_mul]
  congr 1
  funext z
  simp [atomFn]

lemma rotate_nodes (c : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) :
    atomFn 1 (fun j => v j * c) m = fun z => atomFn 1 v m (c * z) := by
  funext z
  simp only [atomFn, herglotz, mul_assoc]

/-- Normalize the coefficient by a rotation of the nodes alone. -/
lemma normalize_nodes (hn : 1 ≤ n) (he : IsExtremal n (atomFn 1 v m)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ IsExtremal n (atomFn 1 (fun j => v j * c) m) ∧
      Normalized n (atomFn 1 (fun j => v j * c) m) := by
  let w := coeff n (atomFn 1 v m)
  have hp : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) (lower_of_extremal hn he)
  have hnorm : ‖-(‖w‖ : ℂ) / w‖ = 1 := by
    rw [norm_div, norm_neg, Complex.norm_of_nonneg (norm_nonneg _), div_self hp.ne']
  obtain ⟨c, hc, hpow⟩ := unit_nth_root hn hnorm
  refine ⟨c, hc, ?_⟩
  rw [rotate_nodes]
  have hcoeff : coeff n (fun z => atomFn 1 v m (c * z)) = -(‖w‖ : ℂ) := by
    rw [coeff_scale he.1.1 hc.le, hpow]
    exact div_mul_cancel₀ _ (norm_pos_iff.mp hp)
  have hsize : ‖coeff n (fun z => atomFn 1 v m (c * z))‖ = ‖w‖ := by
    rw [hcoeff, norm_neg, Complex.norm_of_nonneg (norm_nonneg _)]
  refine ⟨⟨?_, fun g hg => (he.2 g hg).trans_eq hsize.symm⟩, ?_, ?_⟩
  · simpa using admissible_rotate he.1 (ζ := 1) norm_one hc
  · have ha : atomFn 1 v m 0 = (Real.exp (-(∑ j, m j)) : ℂ) := by
      simp [atomFn, herglotz]
    dsimp only
    rw [mul_zero, ha, Complex.norm_of_nonneg (Real.exp_pos _).le]
  · rw [hsize]
    exact hcoeff

end Krzyz.Trace
