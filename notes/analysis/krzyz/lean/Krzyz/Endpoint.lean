module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Local estimate at an endpoint of the inverse phase

A holomorphic local right inverse X approaches a zero of order d of
Q − q₀. Taking a d-th power removes the choice of root, so the estimate
is uniform on any approach region where the branch is defined. We do
not assume an expansion of X itself.
-/

open Filter Topology Asymptotics

@[expose] public section
noncomputable section
namespace Krzyz.Endpoint

variable {Q X : ℂ → ℂ} {a q₀ : ℂ} {l : Filter ℂ} {k : ℕ}

/-- Hypotheses on the inverse away from the singular point. The local
identity in a neighborhood of each q permits differentiation there. -/
structure Branch (Q X : ℂ → ℂ) (a : ℂ) (l : Filter ℂ) : Prop where
  approaches : Tendsto X l (𝓝 a)
  inverse : ∀ᶠ q in l, DifferentiableAt ℂ X q ∧ (Q ∘ X) =ᶠ[𝓝 q] id

lemma factor_derivative {H : ℂ → ℂ} (hH : AnalyticAt ℂ H a)
    (he : (fun z => Q z - q₀) =ᶠ[𝓝 a] fun z => (z - a) ^ (k + 1) * H z) :
    ∀ᶠ z in 𝓝 a, HasDerivAt (fun w => Q w - q₀)
      ((z - a) ^ k * (((k : ℂ) + 1) * H z + (z - a) * deriv H z)) z := by
  filter_upwards [he.eventuallyEq_nhds, hH.eventually_analyticAt] with z hz hHz
  have hd := (((hasDerivAt_id' z).sub_const a).fun_pow (k + 1)).fun_mul
    hHz.differentiableAt.hasDerivAt
  apply HasDerivAt.congr_of_eventuallyEq _ hz
  convert hd using 1
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
  ring

theorem powered_limit (b : Branch Q X a l) (hQ : AnalyticAt ℂ Q a)
    (ord : analyticOrderAt (fun z => Q z - q₀) a = ↑(k + 1 : ℕ)) :
    ∃ c : ℂ, c ≠ 0 ∧
      Tendsto (fun q => deriv X q ^ (k + 1) * (q - q₀) ^ k) l (𝓝 c) := by
  have hq : AnalyticAt ℂ (fun z => Q z - q₀) a := hQ.sub analyticAt_const
  obtain ⟨H, hH, hne, hf⟩ := hq.analyticOrderAt_eq_natCast.mp ord
  have he : (fun z => Q z - q₀) =ᶠ[𝓝 a] fun z => (z - a) ^ (k + 1) * H z := hf
  let B (z : ℂ) := ((k : ℂ) + 1) * H z + (z - a) * deriv H z
  have hb : B a ≠ 0 := by
    have hn : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
    simp [B, hn, hne]
  have hcont : ContinuousAt B a :=
    (continuousAt_const.mul hH.continuousAt).add
      ((continuousAt_id.sub continuousAt_const).mul hH.deriv.continuousAt)
  refine ⟨H a ^ k / B a ^ (k + 1), div_ne_zero (pow_ne_zero _ hne) (pow_ne_zero _ hb), ?_⟩
  have hlim := ((hH.continuousAt.tendsto.comp b.approaches).pow k).div
    ((hcont.tendsto.comp b.approaches).pow (k + 1)) (pow_ne_zero _ hb)
  apply hlim.congr'
  filter_upwards [b.inverse, b.approaches.eventually he,
    b.approaches.eventually (factor_derivative hH he),
    b.approaches.eventually (hcont.eventually_ne hb)] with q hi hqval hd hbq
  have hcomp : (fun z => z - q₀) =ᶠ[𝓝 q] (fun w => Q w - q₀) ∘ X := by
    filter_upwards [hi.2] with w hw
    exact congrArg (fun z => z - q₀) hw.symm
  have hchain : ((X q - a) ^ k * B (X q)) * deriv X q = 1 :=
    ((hd.comp q hi.1.hasDerivAt).congr_of_eventuallyEq hcomp).unique
      ((hasDerivAt_id' q).sub_const q₀)
  have hval : q - q₀ = (X q - a) ^ (k + 1) * H (X q) :=
    hcomp.eq_of_nhds.trans hqval
  change H (X q) ^ k / B (X q) ^ (k + 1) = _
  rw [hval, div_eq_iff (pow_ne_zero _ hbq)]
  calc
    H (X q) ^ k = H (X q) ^ k * (((X q - a) ^ k * B (X q)) * deriv X q) ^ (k + 1) := by
      rw [hchain, one_pow, mul_one]
    _ = _ := by
      simp only [mul_pow, ← pow_mul]
      rw [Nat.mul_comm k (k + 1)]
      ring

private lemma power_bound {g : ℂ → ℂ} {d : ℕ} (hd : d ≠ 0) {r : ℝ}
    {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ᶠ q in l, ‖g q‖ ^ d ≤ C * ‖q - q₀‖ ^ (r * (d : ℝ))) :
    g =O[l] (fun q => ‖q - q₀‖ ^ r) := by
  apply IsBigO.of_bound C
  filter_upwards [h] with q hq
  have hp := Real.rpow_nonneg (norm_nonneg (q - q₀)) r
  rw [Real.norm_of_nonneg hp]
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (zero_le_one.trans hC) hp) hd).mp
  rw [mul_pow, ← Real.rpow_mul_natCast (norm_nonneg _)]
  exact hq.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hC hd) (by positivity))

theorem derivative_bound (b : Branch Q X a l) (hQ : AnalyticAt ℂ Q a)
    (ord : analyticOrderAt (fun z => Q z - q₀) a = ↑(k + 1 : ℕ))
    (hne : ∀ᶠ q in l, q ≠ q₀) :
    deriv X =O[l] (fun q => ‖q - q₀‖ ^ (-(k : ℝ) / ((k + 1 : ℕ) : ℝ))) := by
  obtain ⟨c, _, hc⟩ := powered_limit b hQ ord
  have hc1 : 1 ≤ ‖c‖ + 1 := by linarith [norm_nonneg c]
  apply power_bound (Nat.succ_ne_zero k) hc1
  filter_upwards [hne, hc.norm.eventually (gt_mem_nhds (show ‖c‖ < ‖c‖ + 1 by linarith))]
    with q hq he
  rw [norm_mul, norm_pow, norm_pow] at he
  have hn : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ hn, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hq)) k)).mpr he.le

theorem displacement_bound {d : ℕ} (hd : d ≠ 0) (b : Branch Q X a l)
    (hQ : AnalyticAt ℂ Q a) (ord : analyticOrderAt (fun z => Q z - q₀) a = (d : ℕ∞)) :
    (fun q => X q - a) =O[l] (fun q => ‖q - q₀‖ ^ (1 / (d : ℝ))) := by
  have hq : AnalyticAt ℂ (fun z => Q z - q₀) a := hQ.sub analyticAt_const
  obtain ⟨H, hH, hne, hf⟩ := hq.analyticOrderAt_eq_natCast.mp ord
  have hinv := (hH.continuousAt.tendsto.comp b.approaches).inv₀ hne
  have hc1 : 1 ≤ ‖(H a)⁻¹‖ + 1 := by linarith [norm_nonneg (H a)⁻¹]
  apply power_bound hd hc1
  filter_upwards [b.inverse, b.approaches.eventually hf,
    b.approaches.eventually (hH.continuousAt.eventually_ne hne),
    hinv.norm.eventually (gt_mem_nhds (show ‖(H a)⁻¹‖ < ‖(H a)⁻¹‖ + 1 by linarith))]
    with q hi he hn hbound
  have hval : q - q₀ = (X q - a) ^ d * H (X q) := by
    have hqX : Q (X q) = q := hi.2.eq_of_nhds
    exact (congrArg (fun w => w - q₀) hqX.symm).trans he
  have hn' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  rw [div_mul_cancel₀ _ hn', Real.rpow_one]
  calc
    ‖X q - a‖ ^ d = ‖(H (X q))⁻¹‖ * ‖q - q₀‖ := by
      rw [hval, ← norm_mul, mul_left_comm, inv_mul_cancel₀ hn, mul_one, norm_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound.le (norm_nonneg _)

lemma contact_order (hQ : AnalyticAt ℂ Q a) (hc : deriv Q a = 0)
    (hh : iteratedDeriv 2 Q a ≠ 0 ∨ iteratedDeriv 3 Q a ≠ 0) :
    analyticOrderAt (fun z => Q z - Q a) a = ↑(2 : ℕ) ∨
    analyticOrderAt (fun z => Q z - Q a) a = ↑(3 : ℕ) := by
  have hq : AnalyticAt ℂ (fun z => Q z - Q a) a := hQ.sub analyticAt_const
  have hD (i : ℕ) (hi : i ≠ 0) :
      iteratedDeriv i (fun z => Q z - Q a) a = iteratedDeriv i Q a := by
    rw [iteratedDeriv_fun_sub hQ.contDiffAt (contDiffAt_const (c := Q a)),
      iteratedDeriv_const, ite_eq_right hi, sub_zero]
  by_cases h2 : iteratedDeriv 2 Q a = 0
  · right
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hq).mpr
    refine ⟨?_, by rw [hD 3 (by decide)]; exact hh.resolve_left (not_ne_iff.mpr h2)⟩
    intro i hi
    interval_cases i
    · simp
    · rw [hD 1 one_ne_zero, iteratedDeriv_one, hc]
    · rw [hD 2 (by decide), h2]
  · left
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hq).mpr
    refine ⟨?_, by rw [hD 2 (by decide)]; exact h2⟩
    intro i hi
    interval_cases i
    · simp
    · rw [hD 1 one_ne_zero, iteratedDeriv_one, hc]

private lemma weaken_exponent (hl : Tendsto id l (𝓝[≠] q₀)) {r s : ℝ} (hrs : s ≤ r) :
    (fun q => ‖q - q₀‖ ^ r) =O[l] (fun q => ‖q - q₀‖ ^ s) := by
  have hlim : Tendsto id l (𝓝 q₀) := hl.mono_right nhdsWithin_le_nhds
  apply IsBigO.of_bound 1
  filter_upwards [hl.eventually self_mem_nhdsWithin,
    hlim.eventually (Metric.ball_mem_nhds q₀ zero_lt_one)] with q hq hball
  have hp : 0 < ‖q - q₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq)
  have hs : ‖q - q₀‖ ≤ 1 := by
    rw [← dist_eq_norm]
    exact (show dist q q₀ < 1 from hball).le
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hp.le _), one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
  exact Real.rpow_le_rpow_of_exponent_ge hp hs hrs

/-- The two endpoint estimates used in §§2–3. The filter can be the
punctured half-disk, a slit neighborhood, or a restriction of either. -/
theorem estimates (b : Branch Q X a l) (hl : Tendsto id l (𝓝[≠] (Q a)))
    (hQ : AnalyticAt ℂ Q a) (hc : deriv Q a = 0)
    (hh : iteratedDeriv 2 Q a ≠ 0 ∨ iteratedDeriv 3 Q a ≠ 0) :
    (fun q => X q - a) =O[l] (fun q => ‖q - Q a‖ ^ ((1 : ℝ) / 3)) ∧
    deriv X =O[l] (fun q => ‖q - Q a‖ ^ ((-2 : ℝ) / 3)) := by
  have hne : ∀ᶠ q in l, q ≠ Q a := hl.eventually self_mem_nhdsWithin
  rcases contact_order hQ hc hh with h2 | h3
  · exact ⟨(displacement_bound (d := 2) (by decide) b hQ h2).trans
        (weaken_exponent hl (by norm_num)),
      (derivative_bound (k := 1) b hQ h2 hne).trans (weaken_exponent hl (by norm_num))⟩
  · exact ⟨(displacement_bound (d := 3) (by decide) b hQ h3).trans
        (weaken_exponent hl (by norm_num)),
      (derivative_bound (k := 2) b hQ h3 hne).trans (weaken_exponent hl (by norm_num))⟩

end Krzyz.Endpoint
