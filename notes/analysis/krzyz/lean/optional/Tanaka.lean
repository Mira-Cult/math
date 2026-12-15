import Krzyz.Rotation
import Krzyz.Deficit
import TruthMines.KrzyzUniformBound.AtomicBoundaryIntegral

/-!
# From atomic coefficients to the coefficient on the open disk

The two imported reduction lemmas are from Tanaka's formalization, at
the revision and digests in the replay script. Here the hypothesis
is directly about Taylor coefficients of atomic functions, without
quantifying over offsets in an oscillatory integral.
-/

open TruthMines.KrzyzUniformBound Filter Set Topology

namespace Krzyz

/-- A nonnegative bound on atomic coefficients extends to the whole class.
The argument uses positive radii strictly less than one. It gives no
rigidity statement for an extremizer. -/
theorem bound_of_atomic_coefficients {C : ℝ} (hC : 0 ≤ C)
    {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ a : AtomicConfig, a.N ≤ n → ‖coeff n (atomicInner a)‖ ≤ C)
    {f : ℂ → ℂ} (hf : Admissible f) : ‖coeff n f‖ ≤ C := by
  rcases exists_holomorphic_neg_log f hf.1
      (fun z hz => norm_pos_iff.mp (hf.2 z hz).1)
      (fun z hz => (hf.2 z hz).2.le) with
      h | ⟨ζ, p, hζ, hp, him, hpos, hrep⟩
  · simpa [coeff, h n hn] using hC
  have hlim : Tendsto (fun r : ℝ => r ^ n * ‖coeff n f‖)
      (𝓝[<] 1) (𝓝 ‖coeff n f‖) := by
    have h := (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Iio (1 : ℝ)) (tendsto_id (α := ℝ) (x := 𝓝 1))).pow n
    simpa using h.mul (tendsto_const_nhds (x := ‖coeff n f‖))
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by exact zero_lt_one)] with r hr
  have hr' : ‖(r : ℂ)‖ = r := (Complex.norm_real r).trans (Real.norm_of_nonneg hr.1.le)
  have hrle : ‖(r : ℂ)‖ ≤ 1 := hr'.le.trans hr.2.le
  let g : ℂ → ℂ := fun z => Complex.exp (-p ((r : ℂ) * z))
  have he : (fun z => f ((r : ℂ) * z)) =ᶠ[𝓝 (0 : ℂ)] fun z => ζ * g z :=
    eventuallyEq_of_mem (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one) fun _ hz =>
      hrep _ (mul_mem_disk hrle hz)
  have eq : r ^ n * ‖coeff n f‖ = ‖coeff n g‖ := by
    rw [← hr', ← norm_pow, ← norm_mul, ← coeff_scale hf.1 hrle]
    unfold coeff
    rw [he.iteratedDeriv_eq n, iteratedDeriv_const_mul_field, mul_div_assoc, norm_mul, hζ, one_mul]
  rw [eq]
  rcases exists_atomic_dominating_coeff p hp him hpos n hn r hr.1 hr.2 with h | ⟨a, hN, hd⟩
  · simpa [coeff, g, h] using hC
  · exact hd.trans (ha a hN)

/-- For the upper bound, a single phase decomposition is sufficient if
its M dominates the atomic coefficients. The existence of this dominating
decomposition still has to be proved. -/
theorem bound_of_dominating_period {N n : ℕ} (hn : 1 ≤ n)
    (p : Period N) {M : ℝ} (h : p.Moments n M) (c : p.Comparison)
    (hd : ∀ a : AtomicConfig, a.N ≤ n → ‖coeff n (atomicInner a)‖ ≤ M)
    {f : ℂ → ℂ} (hf : Admissible f) : ‖coeff n f‖ ≤ 2 / Real.exp 1 :=
  bound_of_atomic_coefficients (by positivity) hn (fun a ha =>
    (hd a ha).trans (p.bound hn h c)) hf

end Krzyz

#print axioms TruthMines.KrzyzUniformBound.krzyz_reduction_to_atomic_cos_integral
#print axioms Krzyz.bound_of_atomic_coefficients
#print axioms Krzyz.bound_of_dominating_period
