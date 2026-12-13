module

public import Krzyz.Positive
public import Krzyz.Cutoff
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Horizontal coefficient integrals for the primary inverse
-/

open Complex Metric Set Filter Topology
@[expose] public section
noncomputable section
namespace Krzyz.Phase

variable {n N : ℕ} {f : ℂ → ℂ}

private def line (y t : ℝ) : ℂ := (t : ℂ) + (y : ℂ) * I

private lemma line_im (y t : ℝ) : (line y t).im = y := by simp [line]

private lemma line_add_period (y t : ℝ) (n : ℕ) :
    line y (t + period n) = line y t + period n := by
  simp [line]
  ring

private lemma lift_line_circle (hn : 1 ≤ n) (y θ : ℝ) :
    lift n (line y ((n : ℝ) * θ)) =
      circleMap 0 (Real.exp (-y / n)) θ := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  unfold lift line circleMap
  push_cast
  have he : I * ((n : ℂ) * (θ : ℂ) + (y : ℂ) * I) / n =
      ((-y / n : ℝ) : ℂ) + (θ : ℂ) * I := by
    push_cast
    field_simp
    rw [mul_add, ← mul_assoc I I (y : ℂ), I_mul_I]
    ring
  rw [he, Complex.exp_add]
  push_cast
  ring

private lemma lift_pow (hn : 1 ≤ n) (z : ℂ) :
    (lift n z) ^ n = exp (I * z) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  unfold lift
  rw [← Complex.exp_nat_mul]
  congr 1
  field_simp

private lemma line_exp_periodic (n : ℕ) (y t : ℝ) :
    exp (I * line y (t + period n)) = exp (I * line y t) := by
  rw [line_add_period, mul_add, Complex.exp_add]
  have h : exp (I * (period n : ℂ)) = 1 := by
    unfold period
    push_cast
    simpa [mul_assoc, mul_comm, mul_left_comm] using Complex.exp_nat_mul_two_pi_mul_I n
  simp [h]

private lemma circle_minus_integrand (hn : 1 ≤ n) (y θ : ℝ) (f : ℂ → ℂ) :
    deriv (circleMap 0 (Real.exp (-y / n))) θ *
      ((1 / circleMap 0 (Real.exp (-y / n)) θ ^ (n + 1)) *
        f (circleMap 0 (Real.exp (-y / n)) θ)) =
      I * (exp (-(I * line y ((n : ℝ) * θ))) *
        f (lift n (line y ((n : ℝ) * θ)))) := by
  let z := line y ((n : ℝ) * θ)
  have he : circleMap 0 (Real.exp (-y / n)) θ = lift n z :=
    (lift_line_circle hn y θ).symm
  have hz : lift n z ≠ 0 := by unfold lift; exact exp_ne_zero _
  rw [deriv_circleMap, he]
  have hpow : (lift n z) ^ n = exp (I * z) := lift_pow hn z
  have he' : exp (-(I * z)) = (lift n z ^ n)⁻¹ := by rw [hpow, exp_neg]
  change lift n z * I * ((1 / lift n z ^ (n + 1)) * f (lift n z)) =
    I * (exp (-(I * z)) * f (lift n z))
  rw [he']
  field_simp [hz]
  rw [pow_succ]
  ring

private lemma circle_plus_integrand (hn : 1 ≤ n) (y θ : ℝ) (f : ℂ → ℂ) :
    deriv (circleMap 0 (Real.exp (-y / n))) θ *
      ((circleMap 0 (Real.exp (-y / n)) θ ^ (n - 1) /
        f (circleMap 0 (Real.exp (-y / n)) θ))) =
      I * (exp (I * line y ((n : ℝ) * θ)) /
        f (lift n (line y ((n : ℝ) * θ)))) := by
  let z := line y ((n : ℝ) * θ)
  have he : circleMap 0 (Real.exp (-y / n)) θ = lift n z :=
    (lift_line_circle hn y θ).symm
  have hz : lift n z ≠ 0 := by unfold lift; exact exp_ne_zero _
  rw [deriv_circleMap, he, ← lift_pow hn z]
  have hn' : n - 1 + 1 = n := by omega
  change lift n z * I * (lift n z ^ (n - 1) / f (lift n z)) =
    I * (lift n z ^ n / f (lift n z))
  rw [show lift n z ^ n = lift n z ^ (n - 1) * lift n z by rw [← pow_succ, hn']]
  ring

private lemma atoms_analyticOn (a : Atoms N f) :
    AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) := by
  have h := Krzyz.Trace.atomFn_analyticOn a.node a.mass a.unit (ξ := (1 : ℂ))
  apply h.congr Metric.isOpen_ball
  intro z hz
  simpa [Krzyz.Trace.atomFn, Krzyz.herglotz] using (a.repr z hz).symm

private lemma base_minus_theta (a : Atoms N f) (hn : 1 ≤ n) (y : ℝ) (hy : 0 < y) :
    (∫ θ : ℝ in 0..2 * Real.pi,
      exp (-(I * line y ((n : ℝ) * θ))) * f (lift n (line y ((n : ℝ) * θ)))) =
      (2 * Real.pi : ℂ) * coeff n f := by
  let r := Real.exp (-y / n)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    unfold r
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hy) (by positivity)
  have hd : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) r) :=
    (atoms_analyticOn a).differentiableOn.diffContOnCl_ball
      (Metric.closedBall_subset_ball hr1)
  have hc := hd.circleIntegral_one_div_sub_center_pow_smul hr n
  have he : (∮ z in C((0 : ℂ), r), (1 / (z - 0) ^ (n + 1)) • f z) =
      I * ∫ θ : ℝ in 0..2 * Real.pi,
        exp (-(I * line y ((n : ℝ) * θ))) * f (lift n (line y ((n : ℝ) * θ))) := by
    rw [circleIntegral]
    simp only [sub_zero, smul_eq_mul]
    simp_rw [show r = Real.exp (-y / n) from rfl,
      circle_minus_integrand hn]
    rw [← intervalIntegral.integral_const_mul]
  rw [he] at hc
  have hcoeff : I * (∫ θ : ℝ in 0..2 * Real.pi,
      exp (-(I * line y ((n : ℝ) * θ))) * f (lift n (line y ((n : ℝ) * θ)))) =
      (2 * Real.pi * I) * coeff n f := by
    calc
      _ = (2 * Real.pi * I / n.factorial) * iteratedDeriv n f 0 := by
        simpa [smul_eq_mul] using hc
      _ = (2 * Real.pi * I) * coeff n f := by unfold coeff; ring
  apply (mul_left_cancel₀ I_ne_zero)
  simpa [mul_assoc, mul_comm, mul_left_comm] using hcoeff

private def minusFn (n : ℕ) (y : ℝ) (f : ℂ → ℂ) (t : ℝ) : ℂ :=
  exp (-(I * line y t)) * f (lift n (line y t))

private lemma minusFn_periodic (hn : 1 ≤ n) (y : ℝ) (f : ℂ → ℂ) :
    Function.Periodic (minusFn n y f) (period n) := by
  intro t
  simp only [minusFn, line_add_period, lift_periodic hn]
  have he := line_exp_periodic n y t
  rw [line_add_period] at he
  rw [exp_neg, exp_neg, he]

private lemma base_minus (a : Atoms N f) (hn : 1 ≤ n) (y : ℝ) (hy : 0 < y)
    (c : ℝ) :
    (∫ t : ℝ in c..c + period n, minusFn n y f t) =
      (period n : ℂ) * coeff n f := by
  have hsub := intervalIntegral.smul_integral_comp_mul_left (minusFn n y f) (n : ℝ)
    (a := (0 : ℝ)) (b := 2 * Real.pi)
  have hsub' : (n : ℂ) * (∫ θ : ℝ in 0..2 * Real.pi,
        minusFn n y f ((n : ℝ) * θ)) =
      ∫ t : ℝ in 0..period n, minusFn n y f t := by
    convert hsub using 1
    simp only [mul_zero]
    unfold period
    ring_nf
  have hper := (minusFn_periodic hn y f).intervalIntegral_add_eq c 0
  calc
    (∫ t : ℝ in c..c + period n, minusFn n y f t) =
        ∫ t : ℝ in 0..period n, minusFn n y f t := by simpa using hper
    _ = (n : ℂ) * (∫ θ : ℝ in 0..2 * Real.pi,
        minusFn n y f ((n : ℝ) * θ)) := hsub'.symm
    _ = (period n : ℂ) * coeff n f := by
      rw [show (∫ θ : ℝ in 0..2 * Real.pi,
        minusFn n y f ((n : ℝ) * θ)) = (2 * Real.pi : ℂ) * coeff n f from
        base_minus_theta a hn y hy]
      simp [period]
      ring

private lemma atoms_ne_zero (a : Atoms N f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : f z ≠ 0 := by
  rw [a.repr z hz]
  exact exp_ne_zero _

private lemma base_plus_theta (a : Atoms N f) (hn : 1 ≤ n) (y : ℝ) (hy : 0 < y) :
    (∫ θ : ℝ in 0..2 * Real.pi,
      exp (I * line y ((n : ℝ) * θ)) /
        f (lift n (line y ((n : ℝ) * θ)))) = 0 := by
  let r := Real.exp (-y / n)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    unfold r
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hy) (by positivity)
  have hd0 : DifferentiableOn ℂ (fun z : ℂ => z ^ (n - 1) / f z)
      (Metric.ball (0 : ℂ) 1) := by
    apply DifferentiableOn.div (by fun_prop) (atoms_analyticOn a).differentiableOn
    exact fun z hz => atoms_ne_zero a hz
  have hd : DiffContOnCl ℂ (fun z : ℂ => z ^ (n - 1) / f z)
      (Metric.ball (0 : ℂ) r) :=
    hd0.diffContOnCl_ball (Metric.closedBall_subset_ball hr1)
  have hc := hd.circleIntegral_eq_zero hr.le
  have he : (∮ z in C((0 : ℂ), r), z ^ (n - 1) / f z) =
      I * ∫ θ : ℝ in 0..2 * Real.pi,
        exp (I * line y ((n : ℝ) * θ)) /
          f (lift n (line y ((n : ℝ) * θ))) := by
    rw [circleIntegral]
    simp only [smul_eq_mul]
    simp_rw [show r = Real.exp (-y / n) from rfl, circle_plus_integrand hn]
    rw [← intervalIntegral.integral_const_mul]
  rw [he] at hc
  exact (mul_eq_zero.mp hc).resolve_left I_ne_zero

private def plusFn (n : ℕ) (y : ℝ) (f : ℂ → ℂ) (t : ℝ) : ℂ :=
  exp (I * line y t) / f (lift n (line y t))

private lemma plusFn_periodic (hn : 1 ≤ n) (y : ℝ) (f : ℂ → ℂ) :
    Function.Periodic (plusFn n y f) (period n) := by
  intro t
  simp only [plusFn, line_add_period, lift_periodic hn]
  rw [← line_add_period]
  exact congrArg (fun z => z / f (lift n (line y t))) (line_exp_periodic n y t)

private lemma base_plus (a : Atoms N f) (hn : 1 ≤ n) (y : ℝ) (hy : 0 < y)
    (c : ℝ) :
    (∫ t : ℝ in c..c + period n, plusFn n y f t) = 0 := by
  have hsub := intervalIntegral.smul_integral_comp_mul_left (plusFn n y f) (n : ℝ)
    (a := (0 : ℝ)) (b := 2 * Real.pi)
  have hsub' : (n : ℂ) * (∫ θ : ℝ in 0..2 * Real.pi,
        plusFn n y f ((n : ℝ) * θ)) =
      ∫ t : ℝ in 0..period n, plusFn n y f t := by
    convert hsub using 1
    simp only [mul_zero]
    unfold period
    ring_nf
  have hper := (plusFn_periodic hn y f).intervalIntegral_add_eq c 0
  calc
    (∫ t : ℝ in c..c + period n, plusFn n y f t) =
        ∫ t : ℝ in 0..period n, plusFn n y f t := by simpa using hper
    _ = (n : ℂ) * (∫ θ : ℝ in 0..2 * Real.pi,
        plusFn n y f ((n : ℝ) * θ)) := hsub'.symm
    _ = 0 := by rw [show (∫ θ : ℝ in 0..2 * Real.pi,
        plusFn n y f ((n : ℝ) * θ)) = 0 from base_plus_theta a hn y hy]; ring

private lemma upper_ball_of_bounds (K : Set ℂ) (δ M : ℝ) (hδ : 0 < δ)
    (hb : ∀ z ∈ K, δ ≤ z.im ∧ ‖z‖ ≤ M) :
    ∃ H R : ℝ, 0 < R ∧ K ⊆ Metric.ball ((H : ℂ) * I) R ∧
      Metric.ball ((H : ℂ) * I) R ⊆ Krzyz.Slit.upper := by
  let H := M ^ 2 / δ + δ + 1
  let R := H - δ / 2
  have hHδ : M ^ 2 < H * δ := by
    dsimp [H]
    have he : δ ≠ 0 := ne_of_gt hδ
    field_simp
    nlinarith [sq_nonneg δ]
  have hR : 0 < R := by
    dsimp [R, H]
    have hM : 0 ≤ M ^ 2 / δ := div_nonneg (sq_nonneg _) hδ.le
    linarith
  refine ⟨H, R, hR, ?_, ?_⟩
  · intro z hz
    obtain ⟨hzim, hznorm⟩ := hb z hz
    have hsq : ‖z - (H : ℂ) * I‖ ^ 2 = ‖z‖ ^ 2 + H ^ 2 - 2 * H * z.im := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      ring
    have hnormsq : ‖z‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg z]
    have hlt : ‖z - (H : ℂ) * I‖ ^ 2 < R ^ 2 := by
      rw [hsq]
      dsimp [R]
      nlinarith [sq_nonneg δ]
    have hnorm : ‖z - (H : ℂ) * I‖ < R := by nlinarith [norm_nonneg (z - (H : ℂ) * I)]
    simpa [Metric.mem_ball, dist_eq_norm] using hnorm
  · intro z hz
    have hn : ‖z - (H : ℂ) * I‖ < R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hi := abs_im_le_norm (z - (H : ℂ) * I)
    have hi' : |z.im - H| < R := by
      simpa [Complex.sub_im, Complex.mul_im] using lt_of_le_of_lt hi hn
    have hh : δ / 2 < z.im := by
      have := (abs_lt.mp hi').1
      dsimp [R] at this
      linarith
    exact lt_of_lt_of_le (by linarith : 0 < δ / 2) (le_of_lt hh)

private lemma primary_im_ge (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X) {q : ℂ}
    (hq : q ∈ Krzyz.Slit.upper) : q.im ≤ (X q).im := by
  obtain ⟨hXu, hQ, _, _⟩ := hX.2 q hq
  have hY : 0 ≤ (Y a n (X q)).im := by
    simpa only [Y, diskY, term] using
      im_diskY a (lift_disk hn hXu)
  have hqi := congrArg Complex.im hQ
  change (X q).im - (Y a n (X q)).im = q.im at hqi
  linarith

private lemma primary_path_ball (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X) (y : ℝ) (hy : 0 < y) (c : ℝ) :
    ∃ H R : ℝ, 0 < R ∧
      (∀ t ∈ Icc c (c + period n), X (line y t) ∈ Metric.ball ((H : ℂ) * I) R) ∧
      (∀ t ∈ Icc (X (line y c)).re ((X (line y c)).re + period n),
        line (X (line y c)).im t ∈ Metric.ball ((H : ℂ) * I) R) ∧
      Metric.ball ((H : ℂ) * I) R ⊆ Krzyz.Slit.upper := by
  let z₀ := X (line y c)
  let S : Set ℂ := (fun t : ℝ => X (line y t)) '' Icc c (c + period n)
  let T : Set ℂ := (line z₀.im) '' Icc z₀.re (z₀.re + period n)
  let K := S ∪ T
  have hline (h : ℝ) : Continuous (line h) := by unfold line; fun_prop
  have hXline : Continuous (fun t : ℝ => X (line y t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hX.1 _ (by simpa [Krzyz.Slit.upper, line_im] using hy)).continuousAt.comp
      (hline y).continuousAt
  have hK : IsCompact K :=
    (isCompact_Icc.image hXline).union
      (isCompact_Icc.image (hline z₀.im))
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hK.isBounded
  have hbounds : ∀ z ∈ K, y ≤ z.im ∧ ‖z‖ ≤ M := by
    intro z hz
    have hznorm : ‖z‖ ≤ M := by
      have hball := hM hz
      simpa [Metric.mem_closedBall, dist_zero_right] using hball
    constructor
    · rcases hz with hS | hT
      · obtain ⟨t, ht, rfl⟩ := hS
        simpa [line_im] using primary_im_ge a hn hX
          (by simpa [Krzyz.Slit.upper, line_im] using hy : line y t ∈ Krzyz.Slit.upper)
      · obtain ⟨t, ht, rfl⟩ := hT
        have hq : line y c ∈ Krzyz.Slit.upper := by
          simpa [Krzyz.Slit.upper, line_im] using hy
        simpa [line_im, z₀] using primary_im_ge a hn hX hq
    · exact hznorm
  obtain ⟨H, R, hR, hKB, hBU⟩ := upper_ball_of_bounds K y M hy hbounds
  refine ⟨H, R, hR, ?_, ?_, hBU⟩
  · intro t ht
    exact hKB (Or.inl ⟨t, ht, rfl⟩)
  · intro t ht
    exact hKB (Or.inr ⟨t, ht, rfl⟩)

private lemma hasDerivAt_comp_line {A : ℂ → ℂ} {A' : ℂ} (y t : ℝ)
    (hA : HasDerivAt A A' (line y t)) :
    HasDerivAt (fun s : ℝ => A (line y s)) A' t := by
  have h := hA.comp (t : ℂ) ((hasDerivAt_id' (t : ℂ)).add_const ((y : ℂ) * I))
  convert h.comp_ofReal using 1 <;> simp [line]

private def minusG (n : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  exp (-(I * z)) * f (lift n z)

private def plusG (n : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  exp (I * z) / f (lift n z)

private lemma minusG_analyticOn (a : Atoms N f) (hn : 1 ≤ n) :
    AnalyticOnNhd ℂ (minusG n f) Krzyz.Slit.upper := by
  intro z hz
  have hf : AnalyticAt ℂ (fun z => f (lift n z)) z :=
    ((atoms_analyticOn a) _ (lift_disk hn hz)).comp (analytic_lift n z)
  exact ((analyticAt_const.mul analyticAt_id).neg.cexp').mul hf

private lemma plusG_analyticOn (a : Atoms N f) (hn : 1 ≤ n) :
    AnalyticOnNhd ℂ (plusG n f) Krzyz.Slit.upper := by
  intro z hz
  have hf : AnalyticAt ℂ (fun z => f (lift n z)) z :=
    ((atoms_analyticOn a) _ (lift_disk hn hz)).comp (analytic_lift n z)
  exact ((analyticAt_const.mul analyticAt_id).cexp').div hf
    (atoms_ne_zero a (lift_disk hn hz))

private lemma minusG_primary (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X) {q : ℂ}
    (hq : q ∈ Krzyz.Slit.upper) :
    minusG n f (X q) = exp (-(I * q)) := by
  obtain ⟨hz, heq, _, _⟩ := hX.2 q hq
  have he : -(I * q) = -(I * X q) + I * Y a n (X q) := by
    conv_lhs => rw [← heq]
    unfold Q
    ring
  rw [he, Complex.exp_add, phase_eq a hn hz]
  rfl

private lemma plusG_primary (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X) {q : ℂ}
    (hq : q ∈ Krzyz.Slit.upper) :
    plusG n f (X q) = exp (I * q) := by
  obtain ⟨hz, heq, _, _⟩ := hX.2 q hq
  have he : I * q = I * X q - I * Y a n (X q) := by
    conv_lhs => rw [← heq]
    unfold Q
    ring
  rw [he, Complex.exp_sub, phase_eq a hn hz]
  rfl

private lemma primary_integral_eq_base (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X) (G : ℂ → ℂ)
    (hG : AnalyticOnNhd ℂ G Krzyz.Slit.upper)
    (y : ℝ) (hy : 0 < y) (c : ℝ) :
    (∫ t : ℝ in c..c + period n,
      G (X (line y t)) * deriv X (line y t)) =
    ∫ t : ℝ in (X (line y c)).re..(X (line y c)).re + period n,
      G (line (X (line y c)).im t) := by
  obtain ⟨H, R, hR, hpath, hstraight, hBU⟩ := primary_path_ball a hn hX y hy c
  let B := Metric.ball ((H : ℂ) * I) R
  obtain ⟨F, hF⟩ := (hG.differentiableOn.mono hBU).isExactOn_ball
  have hline (h : ℝ) : Continuous (line h) := by unfold line; fun_prop
  have hqu (t : ℝ) : line y t ∈ Krzyz.Slit.upper := by
    simpa [Krzyz.Slit.upper, line_im] using hy
  have hXline : Continuous (fun t : ℝ => X (line y t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hX.1 _ (hqu t)).continuousAt.comp (hline y).continuousAt
  have hGpath : Continuous (fun t : ℝ => G (X (line y t))) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((hG _ (hX.2 _ (hqu t)).1).continuousAt.comp
      (hX.1 _ (hqu t)).continuousAt).comp (hline y).continuousAt
  have hdXpath : Continuous (fun t : ℝ => deriv X (line y t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((hX.1 _ (hqu t)).deriv.continuousAt).comp (hline y).continuousAt
  have hintpath : IntervalIntegrable
      (fun t : ℝ => G (X (line y t)) * deriv X (line y t)) MeasureTheory.volume c (c + period n) :=
    (hGpath.mul hdXpath).intervalIntegrable _ _
  have hderivpath (t : ℝ) (ht : t ∈ uIcc c (c + period n)) :
      HasDerivAt (fun s : ℝ => F (X (line y s)))
        (G (X (line y t)) * deriv X (line y t)) t := by
    have ht' : t ∈ Icc c (c + period n) := by
      have hle : c ≤ c + period n :=
        le_add_of_nonneg_right (by unfold period; positivity)
      simpa only [uIcc_of_le hle] using ht
    have hFX : HasDerivAt (fun q : ℂ => F (X q))
        (G (X (line y t)) * deriv X (line y t)) (line y t) := by
      convert (hF _ (hpath t ht')).comp _
        ((hX.1 _ (hqu t)).differentiableAt.hasDerivAt) using 1
      simp [Function.comp_def]
    exact hasDerivAt_comp_line y t hFX
  have hpathint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderivpath hintpath
  let z₀ := X (line y c)
  have hz₀u : z₀ ∈ Krzyz.Slit.upper := (hX.2 _ (hqu c)).1
  have hz₀pos : 0 < z₀.im := hz₀u
  have hGstraight : Continuous (fun t : ℝ => G (line z₀.im t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hG _ (by simpa [Krzyz.Slit.upper, line_im] using hz₀pos)).continuousAt.comp
      (hline z₀.im).continuousAt
  have hintstraight : IntervalIntegrable (fun t : ℝ => G (line z₀.im t)) MeasureTheory.volume
      z₀.re (z₀.re + period n) := hGstraight.intervalIntegrable _ _
  have hderivstraight (t : ℝ) (ht : t ∈ uIcc z₀.re (z₀.re + period n)) :
      HasDerivAt (fun s : ℝ => F (line z₀.im s)) (G (line z₀.im t)) t := by
    have ht' : t ∈ Icc z₀.re (z₀.re + period n) := by
      have hle : z₀.re ≤ z₀.re + period n :=
        le_add_of_nonneg_right (by unfold period; positivity)
      simpa only [uIcc_of_le hle] using ht
    exact hasDerivAt_comp_line z₀.im t (hF _ (hstraight t ht'))
  have hstraightint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    hderivstraight hintstraight
  have hstart : line z₀.im z₀.re = z₀ := by simp [line]
  have hend : line z₀.im (z₀.re + period n) = z₀ + period n := by
    rw [line_add_period, hstart]
  have hXend : X (line y (c + period n)) = z₀ + period n := by
    rw [line_add_period]
    exact (hX.2 _ (hqu c)).2.2.2
  rw [hXend] at hpathint
  rw [hstart, hend] at hstraightint
  exact hpathint.trans hstraightint.symm

theorem horizontal_minus (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X)
    (y : ℝ) (hy : 0 < y) (c : ℝ) :
    (∫ t : ℝ in c..c + period n,
      deriv X ((t : ℂ) + (y : ℂ) * I) *
        exp (-(I * ((t : ℂ) + (y : ℂ) * I)))) =
      (period n : ℂ) * coeff n f := by
  let z₀ := X (line y c)
  have hq (t : ℝ) : line y t ∈ Krzyz.Slit.upper := by
    simpa [Krzyz.Slit.upper, line_im] using hy
  have hz₀ : 0 < z₀.im := (hX.2 _ (hq c)).1
  calc
    (∫ t : ℝ in c..c + period n,
      deriv X ((t : ℂ) + (y : ℂ) * I) *
        exp (-(I * ((t : ℂ) + (y : ℂ) * I)))) =
      ∫ t : ℝ in c..c + period n,
        minusG n f (X (line y t)) * deriv X (line y t) := by
        congr 1
        funext t
        change deriv X (line y t) * exp (-(I * line y t)) =
          minusG n f (X (line y t)) * deriv X (line y t)
        rw [minusG_primary a hn hX (hq t)]
        ring
    _ = ∫ t : ℝ in z₀.re..z₀.re + period n, minusG n f (line z₀.im t) :=
      primary_integral_eq_base a hn hX (minusG n f) (minusG_analyticOn a hn) y hy c
    _ = (period n : ℂ) * coeff n f := by
      simpa only [minusG, minusFn] using base_minus a hn z₀.im hz₀ z₀.re

theorem horizontal_plus (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X)
    (y : ℝ) (hy : 0 < y) (c : ℝ) :
    (∫ t : ℝ in c..c + period n,
      deriv X ((t : ℂ) + (y : ℂ) * I) *
        exp (I * ((t : ℂ) + (y : ℂ) * I))) = 0 := by
  let z₀ := X (line y c)
  have hq (t : ℝ) : line y t ∈ Krzyz.Slit.upper := by
    simpa [Krzyz.Slit.upper, line_im] using hy
  have hz₀ : 0 < z₀.im := (hX.2 _ (hq c)).1
  calc
    (∫ t : ℝ in c..c + period n,
      deriv X ((t : ℂ) + (y : ℂ) * I) *
        exp (I * ((t : ℂ) + (y : ℂ) * I))) =
      ∫ t : ℝ in c..c + period n,
        plusG n f (X (line y t)) * deriv X (line y t) := by
        congr 1
        funext t
        change deriv X (line y t) * exp (I * line y t) =
          plusG n f (X (line y t)) * deriv X (line y t)
        rw [plusG_primary a hn hX (hq t)]
        ring
    _ = ∫ t : ℝ in z₀.re..z₀.re + period n, plusG n f (line z₀.im t) :=
      primary_integral_eq_base a hn hX (plusG n f) (plusG_analyticOn a hn) y hy c
    _ = 0 := by simpa only [plusG, plusFn] using base_plus a hn z₀.im hz₀ z₀.re

end Krzyz.Phase
