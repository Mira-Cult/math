module

public import Krzyz.Residue
public import Mathlib.Analysis.Calculus.DSlope

/-!
# Far-field estimates for the inverse over a slit

For the branch approaching a simple pole, the cleared equation gives the
first two coefficients in the expansion at infinity. With a real pole and
real residue, the imaginary part decays quadratically on horizontal strips.
The derivative estimate uses the scaled limit from the one-pole calculation.
These bounds apply to the translated branches in §3.
-/

open Filter Topology Set Bornology Asymptotics
@[expose] public section
noncomputable section
namespace Krzyz

private lemma quadratic_decay {V : ℂ → ℂ} {L : ℂ}
    (h : Tendsto (fun q => q ^ 2 * V q) (cobounded ℂ) (𝓝 L)) :
    V =O[cobounded ℂ] (fun q : ℂ => (‖q‖ ^ 2)⁻¹) := by
  apply IsBigO.of_bound (‖L‖ + 1)
  filter_upwards [eventually_ne_cobounded (0 : ℂ),
    h.norm.eventually (gt_mem_nhds (show ‖L‖ < ‖L‖ + 1 by linarith))] with q hq he
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos (norm_pos_iff.mpr hq) 2), mul_comm]
  rw [norm_mul, norm_pow] at he
  exact he.le

namespace QuotientOn

variable (p : QuotientOn) {Z : ℂ → ℂ} {u : ℂ}

/-- The second scaled remainder tends to the residue times the derivative
of the cleared numerator. The branch need only satisfy the inverse equation
for all sufficiently large q. -/
theorem scaled_remainder (hd : ∀ z, p.D z = z - u)
    (hf : DifferentiableAt ℂ p.F u) (hs : ∀ᶠ q in cobounded ℂ, p.Solves q (Z q)) :
    Tendsto (fun q => q ^ 2 * (Z q - u - p.F u / q)) (cobounded ℂ)
      (𝓝 (p.F u * deriv p.F u)) := by
  have hz := p.tends_to_pole hd hs
  have hw := (continuousAt_dslope_same.mpr hf).tendsto.comp hz
  rw [dslope_same] at hw
  apply ((hf.continuousAt.tendsto.comp hz).mul hw).congr'
  filter_upwards [hs, eventually_ne_cobounded (0 : ℂ)] with q hq hne
  have he : p.F (Z q) = q * (Z q - u) := by rw [hq.2, hd]
  have hslope : (Z q - u) * dslope p.F u (Z q) = p.F (Z q) - p.F u :=
    sub_smul_dslope p.F u (Z q)
  change p.F (Z q) * dslope p.F u (Z q) = _
  rw [he, mul_assoc, hslope, he]
  field_simp

/-- The first-order term of the inverse at infinity has coefficient p.F u. -/
theorem expansion (hd : ∀ z, p.D z = z - u)
    (hf : AnalyticAt ℂ p.F u) (hs : ∀ᶠ q in cobounded ℂ, p.Solves q (Z q)) :
    (fun q => Z q - u - p.F u / q) =O[cobounded ℂ] (fun q : ℂ => (‖q‖ ^ 2)⁻¹) :=
  quadratic_decay (p.scaled_remainder hd hf.differentiableAt hs)

end QuotientOn

/-- For a real pole and residue the leading term contributes at most
|A| |Im q| / ‖q‖² to the absolute imaginary part. -/
theorem Slit.im_bound_of_expansion {Z : ℂ → ℂ} {u A : ℝ}
    (he : (fun q => Z q - (u : ℂ) - (A : ℂ) / q) =O[cobounded ℂ]
      (fun q : ℂ => (‖q‖ ^ 2)⁻¹)) :
    ∃ C > 0, ∀ᶠ q in cobounded ℂ, |(Z q).im| ≤ C * (|q.im| + 1) / ‖q‖ ^ 2 := by
  obtain ⟨D, hD, hb⟩ := he.exists_pos
  refine ⟨D + |A|, by positivity, ?_⟩
  filter_upwards [hb.bound] with q hq
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv] at hq
  have h₁ : |(Z q).im - ((A : ℂ) / q).im| ≤ D / ‖q‖ ^ 2 := by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      (Complex.abs_im_le_norm _).trans hq
  have h₂ : |((A : ℂ) / q).im| = |A| * |q.im| / ‖q‖ ^ 2 := by
    simp [Complex.div_im, Complex.normSq_eq_norm_sq, abs_div, abs_mul,
      abs_of_nonneg (sq_nonneg ‖q‖)]
  calc
    |(Z q).im| ≤ |(Z q).im - ((A : ℂ) / q).im| + |((A : ℂ) / q).im| :=
      sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)
    _ ≤ D / ‖q‖ ^ 2 + |A| * |q.im| / ‖q‖ ^ 2 := add_le_add h₁ h₂.le
    _ ≤ _ := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith [abs_nonneg A, mul_nonneg hD.le (abs_nonneg q.im)]

/-- A quantitative form of quadratic decay with a strictly positive cutoff. -/
theorem Slit.bounds_of_decay {V : ℂ → ℂ}
    (h : V =O[cobounded ℂ] (fun q : ℂ => (‖q‖ ^ 2)⁻¹)) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ q : ℂ, R ≤ ‖q‖ → ‖V q‖ ≤ C / ‖q‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := h.exists_pos
  obtain ⟨s, -, hs⟩ := hasBasis_cobounded_norm.eventually_iff.mp hb.bound
  refine ⟨C, max s 1, hC, lt_max_of_lt_right zero_lt_one, ?_⟩
  intro q hq
  have hle := hs (x := q) ((le_max_left s 1).trans hq)
  rwa [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv] at hle

/-- A single pair of constants controls the expansion, the derivative and
the imaginary part in every direction outside a disk. -/
theorem Slit.bounds_of_expansion {Z : ℂ → ℂ} {u A : ℝ}
    (he : (fun q => Z q - (u : ℂ) - (A : ℂ) / q) =O[cobounded ℂ]
      (fun q : ℂ => (‖q‖ ^ 2)⁻¹))
    (hd : deriv Z =O[cobounded ℂ] (fun q : ℂ => (‖q‖ ^ 2)⁻¹)) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ q : ℂ, R ≤ ‖q‖ →
      ‖Z q - (u : ℂ) - (A : ℂ) / q‖ ≤ C / ‖q‖ ^ 2 ∧
      ‖deriv Z q‖ ≤ C / ‖q‖ ^ 2 ∧
      |(Z q).im| ≤ C * (|q.im| + 1) / ‖q‖ ^ 2 := by
  obtain ⟨B, S, hB, hS, hb⟩ := Slit.bounds_of_decay he
  obtain ⟨D, T, -, -, hd'⟩ := Slit.bounds_of_decay hd
  obtain ⟨M, -, hm⟩ := Slit.im_bound_of_expansion he
  obtain ⟨U, -, hu⟩ := hasBasis_cobounded_norm.eventually_iff.mp hm
  refine ⟨max B (max D M), max S (max T U), lt_max_of_lt_left hB, lt_max_of_lt_left hS, ?_⟩
  intro q hq
  obtain ⟨hs, ht, hu'⟩ := (show S ≤ ‖q‖ ∧ T ≤ ‖q‖ ∧ U ≤ ‖q‖ by simpa [max_le_iff] using hq)
  refine ⟨(hb q hs).trans ?_, (hd' q ht).trans ?_, (hu (x := q) hu').trans ?_⟩
  · exact div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · exact div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)) (sq_nonneg _)

namespace Phase.OnePole

variable {n N : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {j : Fin N} {K : Set ℂ}
  {l r : ℝ} {Z : ℂ → ℂ}

/-- The residue in the atomic normalization of §3. -/
theorem expansion {u : ℂ} (s : OnePole a n j u K)
    (hs : ∀ q ∈ Slit.target l r, s.quotient.Solves q (Z q)) :
    (fun q => Z q - u - 2 * n * (a.mass j : ℂ) / q) =O[cobounded ℂ]
      (fun q : ℂ => (‖q‖ ^ 2)⁻¹) := by
  have hu : s.quotient.F u = 2 * n * (a.mass j : ℂ) := by simp [quotient, cleared]
  rw [← hu]
  exact s.quotient.expansion (fun _ => rfl) (analytic_cleared a s.degree s.pole)
    ((Slit.Geometry.outside_compact l r).mono hs)

theorem derivative_decay {u : ℂ} (s : OnePole a n j u K)
    (ha : AnalyticOnNhd ℂ Z (Slit.target l r))
    (hs : ∀ q ∈ Slit.target l r, s.quotient.Solves q (Z q)) :
    deriv Z =O[cobounded ℂ] (fun q : ℂ => (‖q‖ ^ 2)⁻¹) :=
  quadratic_decay (s.limit_derivative ha hs)

theorem im_bound {u : ℝ} (s : OnePole a n j (u : ℂ) K)
    (hs : ∀ q ∈ Slit.target l r, s.quotient.Solves q (Z q)) :
    ∃ C > 0, ∀ᶠ q in cobounded ℂ, |(Z q).im| ≤ C * (|q.im| + 1) / ‖q‖ ^ 2 := by
  apply Slit.im_bound_of_expansion (u := u) (A := 2 * n * a.mass j)
  push_cast
  exact s.expansion hs

theorem im_bound_upper {u : ℝ} (s : OnePole a n j (u : ℂ) K)
    (hs : ∀ q ∈ Slit.target l r, s.quotient.Solves q (Z q)) :
    ∃ C > 0, ∀ᶠ q in cobounded ℂ, 0 ≤ q.im → |(Z q).im| ≤ C * (q.im + 1) / ‖q‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := s.im_bound hs
  refine ⟨C, hC, hb.mono fun q hq hy => ?_⟩
  rwa [abs_of_nonneg hy] at hq

theorem bounds {u : ℝ} (s : OnePole a n j (u : ℂ) K)
    (ha : AnalyticOnNhd ℂ Z (Slit.target l r))
    (hs : ∀ q ∈ Slit.target l r, s.quotient.Solves q (Z q)) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ q : ℂ, R ≤ ‖q‖ →
      ‖Z q - (u : ℂ) - ((2 * n * a.mass j : ℝ) : ℂ) / q‖ ≤ C / ‖q‖ ^ 2 ∧
      ‖deriv Z q‖ ≤ C / ‖q‖ ^ 2 ∧
      |(Z q).im| ≤ C * (|q.im| + 1) / ‖q‖ ^ 2 := by
  apply Slit.bounds_of_expansion _ (s.derivative_decay ha hs)
  push_cast
  exact s.expansion hs

/-- For estimating differences along translated segments, the same cutoff
can be chosen to guarantee differentiability in every direction. -/
theorem bounds_with_deriv {u : ℝ} (s : OnePole a n j (u : ℂ) K)
    (ha : AnalyticOnNhd ℂ Z (Slit.target l r))
    (hs : ∀ q ∈ Slit.target l r, s.quotient.Solves q (Z q)) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ q : ℂ, R ≤ ‖q‖ →
      DifferentiableAt ℂ Z q ∧
      ‖Z q - (u : ℂ) - ((2 * n * a.mass j : ℝ) : ℂ) / q‖ ≤ C / ‖q‖ ^ 2 ∧
      ‖deriv Z q‖ ≤ C / ‖q‖ ^ 2 ∧
      |(Z q).im| ≤ C * (|q.im| + 1) / ‖q‖ ^ 2 := by
  obtain ⟨C, R, hC, hR, h⟩ := s.bounds ha hs
  obtain ⟨S, -, hS⟩ := hasBasis_cobounded_norm.eventually_iff.mp
    (Slit.Geometry.outside_compact l r)
  refine ⟨C, max R S, hC, lt_max_of_lt_left hR, ?_⟩
  intro q hq
  exact ⟨(ha q (hS ((le_max_right R S).trans hq))).differentiableAt,
    h q ((le_max_left R S).trans hq)⟩

end Phase.OnePole

/-- The entire branch off the slit has values in the same compact set. -/
theorem Slit.bounded_of_solves {p : QuotientOn} {l r : ℝ} {Z : ℂ → ℂ}
    (hs : ∀ q ∈ Slit.target l r, p.Solves q (Z q)) :
    ∃ B > 0, ∀ q ∈ Slit.target l r, ‖Z q‖ ≤ B := by
  obtain ⟨B, hb⟩ := p.compact.isBounded.exists_norm_le
  exact ⟨max B 1, lt_max_of_lt_right zero_lt_one,
    fun q hq => (hb _ (hs q hq).1).trans (le_max_left B 1)⟩

/-- For a representative continuous up to the real axis from above, the
off-slit bound passes to the prescribed upper boundary values as well. -/
theorem Slit.bounded_closed_upper {p : QuotientOn} {l r : ℝ} {Z : ℂ → ℂ}
    (hs : ∀ q ∈ Slit.target l r, p.Solves q (Z q))
    (hc : ContinuousOn Z {q : ℂ | 0 ≤ q.im}) :
    ∃ B > 0, ∀ q : ℂ, 0 ≤ q.im → ‖Z q‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := Slit.bounded_of_solves hs
  refine ⟨B, hB, ?_⟩
  intro q hq
  let line (y : ℝ) := q + y * Complex.I
  have hpos : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < (line y).im := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    simpa [line] using add_pos_of_nonneg_of_pos hq (show 0 < y from hy)
  have ht : Tendsto line (𝓝[>] (0 : ℝ)) (𝓝[{z : ℂ | 0 ≤ z.im}] q) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hpos.mono fun _ h => h.le⟩
    have hline : Continuous line := by unfold line; fun_prop
    simpa [line] using (hline.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  exact le_of_tendsto ((hc q hq).tendsto.comp ht).norm
    (hpos.mono fun _ h => hb _ (Slit.mem_target.mpr (Or.inl h.ne')))

end Krzyz
