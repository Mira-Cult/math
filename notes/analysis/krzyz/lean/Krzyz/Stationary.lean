module

public import Krzyz.Atoms
public import Krzyz.Variation
public import Krzyz.Model
public import Krzyz.Kernel
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The sign of τ and its support zeros

A nonnegative increment of a point mass always gives an admissible
competitor. At an atom of positive mass, negative increments of small
magnitude are admissible as well.
-/

@[expose] public section
noncomputable section
open Topology Filter Set
namespace Krzyz

variable {n N : ℕ} {u z : ℂ} {f : ℂ → ℂ}

lemma disk_norm_mul (hu : ‖u‖ = 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖u * z‖ < 1 := by
  simpa only [Metric.mem_ball, dist_zero_right] using mul_mem_disk hu.le hz

lemma herglotz_re_pos (hu : ‖u‖ = 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (herglotz u z).re := by
  have h : ‖-(u * z)‖ < 1 := by rw [norm_neg]; exact disk_norm_mul hu hz
  simpa [herglotz, sub_eq_add_neg] using cayley_re_pos h

lemma herglotz_diff (hu : ‖u‖ = 1) :
    DifferentiableOn ℂ (herglotz u) (Metric.ball 0 1) := by
  intro z hz
  have hden : 1 - u * z ≠ 0 := sub_ne_zero.mpr (by
    intro he
    have h := disk_norm_mul hu hz
    rw [← he, norm_one] at h
    exact (lt_irrefl _ h))
  unfold herglotz
  apply DifferentiableAt.differentiableWithinAt
  fun_prop

lemma vary_diff (hu : ‖u‖ = 1) (hf : Admissible f) (t : ℝ) :
    DifferentiableOn ℂ (vary (herglotz u) f t) (Metric.ball 0 1) :=
  (((differentiableOn_const _).mul (herglotz_diff hu)).cexp).mul hf.1

lemma vary_norm (u : ℂ) (f : ℂ → ℂ) (t : ℝ) (z : ℂ) :
    ‖vary (herglotz u) f t z‖ = Real.exp (-t * (herglotz u z).re) * ‖f z‖ := by
  simp [vary, Complex.norm_exp]

theorem vary_admissible (hu : ‖u‖ = 1) (hf : Admissible f) {t : ℝ} (ht : 0 ≤ t) :
    Admissible (vary (herglotz u) f t) := by
  refine ⟨vary_diff hu hf t, fun z hz => ?_⟩
  rw [vary_norm]
  have h := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (herglotz_re_pos hu hz).le)
  exact ⟨mul_pos (Real.exp_pos _) (hf.2 z hz).1,
    (mul_le_of_le_one_left (norm_nonneg _) h).trans_lt (hf.2 z hz).2⟩

lemma Atoms.vary_admissible_at_node (a : Atoms N f) (hf : Admissible f)
    (i : Fin N) {t : ℝ} (ht : -a.mass i < t) :
    Admissible (vary (herglotz (a.node i)) f t) := by
  refine ⟨vary_diff (a.unit i) hf t, fun z hz => ?_⟩
  rw [vary_norm, a.repr z hz, Complex.norm_exp, ← Real.exp_add, Complex.neg_re, Complex.re_sum]
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h : a.mass i * (herglotz (a.node i) z).re ≤
      ∑ j, a.mass j * (herglotz (a.node j) z).re :=
    Finset.single_le_sum (f := fun j => a.mass j * (herglotz (a.node j) z).re)
      (fun j _ => (mul_pos (a.positive j) (herglotz_re_pos (a.unit j) hz)).le)
      (Finset.mem_univ i)
  rw [← sub_eq_add_neg]
  exact sub_neg.mpr ((mul_lt_mul_of_pos_right (neg_lt.mp ht)
    (herglotz_re_pos (a.unit i) hz)).trans_le h)

def trial (n : ℕ) (u : ℂ) (f : ℂ → ℂ) (t : ℝ) : ℝ :=
  (coeff n (vary (herglotz u) f t)).re

lemma trial_deriv (hu : ‖u‖ = 1) (hf : Admissible f) (h : Normalized n f) :
    HasDerivAt (trial n u f) (tau n f u) 0 := by
  have hz := Metric.mem_ball_self (x := (0 : ℂ)) (show (0 : ℝ) < 1 from zero_lt_one)
  have hc := coeff_herglotz_mul n (hf.1.analyticOnNhd Metric.isOpen_ball 0 hz) u
  have hd := coeff_vary_derivative n
    ((herglotz_diff hu).analyticOnNhd Metric.isOpen_ball 0 hz)
    (hf.1.analyticOnNhd Metric.isOpen_ball 0 hz)
  have he : (-coeff n (fun z => herglotz u z * f z)).re = tau n f u := by
    rw [hc, h.2, Complex.neg_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re]
    simp [tau, trig, Complex.mul_re]
    ring
  rw [← he]
  apply HasDerivAt.real_of_complex (e := fun t => coeff n (vary (herglotz u) f t)) (z := 0)
  simpa using hd

lemma trial_min (hf : IsExtremal n f) (h : Normalized n f) {t : ℝ}
    (ht : Admissible (vary (herglotz u) f t)) : trial n u f 0 ≤ trial n u f t := by
  have he := hf.2 _ ht
  have hp := (abs_le.mp (Complex.abs_re_le_norm (coeff n (vary (herglotz u) f t)))).1
  unfold trial
  rw [Complex.ofReal_zero, vary_zero, h.2, Complex.neg_re, Complex.ofReal_re]
  exact (neg_le_neg he).trans hp

theorem tau_nonneg (hf : IsExtremal n f) (h : Normalized n f)
    (hu : ‖u‖ = 1) : 0 ≤ tau n f u := by
  have hd := trial_deriv hu hf.1 h
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  rw [smul_eq_mul, zero_add]
  exact mul_nonneg (inv_nonneg.mpr hp.le)
    (sub_nonneg.mpr (trial_min hf h (vary_admissible hu hf.1 hp.le)))

theorem Atoms.tau_node (a : Atoms N f) (hf : IsExtremal n f)
    (h : Normalized n f) (i : Fin N) :
    tau n f (a.node i) = 0 := by
  have hmin : IsLocalMin (trial n (a.node i) f) 0 := by
    filter_upwards [lt_mem_nhds (neg_neg_of_pos (a.positive i))] with t ht
    exact trial_min hf h (a.vary_admissible_at_node hf.1 i ht)
  exact hmin.hasDerivAt_eq_zero (trial_deriv (a.unit i) hf.1 h)

theorem tau_zero_count (hn : 1 ≤ n) (hf : IsExtremal n f) (h : Normalized n f)
    (S : Finset ℂ) (hz : ∀ z ∈ S, ‖z‖ = 1 ∧ tau n f z = 0) : S.card ≤ n := by
  have htop : coeff (n - (n - 1 + 1)) f ≠ 0 := by
    rw [show n - (n - 1 + 1) = 0 by omega, coeff_zero]
    exact norm_pos_iff.mp (hf.1.2 0 (Metric.mem_ball_self zero_lt_one)).1
  exact unit_zero_count hn ‖coeff n f‖ (fun k => coeff (n - (k + 1)) f) htop
    (fun _ hu => tau_nonneg hf h hu) S hz

/-- The last paragraph of §7, from equal masses to the actual function.
No classification theorem for full-degree extremizers is used. -/
theorem rigidity_of_masses (hn : 1 ≤ n) (hf : IsExtremal n f) (h : Normalized n f)
    (a : Atoms n f) (hm : ∀ j, a.mass j = 1 / (n : ℝ)) (he : ‖coeff n f‖ = 2 / Real.exp 1) :
    Set.EqOn f (exampleFn n) (Metric.ball 0 1) := by
  have hr := a.roots_vanish hn hm he (fun _ hu => tau_nonneg hf h hu)
  have hall := a.nodes_eq_roots hn (a.tau_node hf h) hr (tau_zero_count hn hf h)
  exact a.eq_example_of_nodes hn hm hall

end Krzyz
