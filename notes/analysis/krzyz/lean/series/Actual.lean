import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A series formulation of the Krzyż conjecture

This file uses only Mathlib. The function is defined on the open disk itself.
The coefficients and convergence of ordinary partial sums are part of the
hypothesis. The two upper bounds use `weak = false` for the open range and
`weak = true` for the closed range. In either case zero is excluded.

See Wikström, arXiv:2610.15206v2, §1 and Conjecture 1.1, and Martín,
Sawyer, Uriarte-Tuero and Vukotić, arXiv:1311.7668v3, Introduction (1)–(2).
-/

noncomputable section
open Filter Topology
open scoped NNReal ENNReal
namespace Independent

abbrev Disc := {z : ℂ // ‖z‖ < 1}

def Series (a : ℕ → ℂ) (f : Disc → ℂ) : Prop :=
  ∀ z : Disc, Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, a k * (z.val ^ k))
    atTop (𝓝 (f z))

def Class (weak : Bool) (a : ℕ → ℂ) (f : Disc → ℂ) : Prop :=
  Series a f ∧ ∀ z, f z ≠ 0 ∧ (if weak then ‖f z‖ ≤ 1 else ‖f z‖ < 1)

def exampleFn (n : ℕ) (u v : ℂ) (z : Disc) : ℂ :=
  u * Complex.exp (((v * z.val) ^ n - 1) / ((v * z.val) ^ n + 1))

def Values (weak : Bool) (n : ℕ) : Set ℝ :=
  {r | ∃ (a : ℕ → ℂ) (f : Disc → ℂ), Class weak a f ∧ ‖a n‖ = r}

def ClassicalStatement (weak : Bool) : Prop :=
  ∀ n : ℕ, 0 < n →
    (sSup (Values weak n) = 2 / Real.exp 1 ∧
     IsGreatest (Values weak n) (2 / Real.exp 1)) ∧
    (∀ (a : ℕ → ℂ) (f : Disc → ℂ), Class weak a f →
      ‖a n‖ ≤ 2 / Real.exp 1 ∧
      (‖a n‖ = 2 / Real.exp 1 ↔
        ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ f = exampleFn n u v)) ∧
    (∀ u v : ℂ, ‖u‖ = 1 → ‖v‖ = 1 →
      ∃ a : ℕ → ℂ, Class weak a (exampleFn n u v) ∧ ‖a n‖ = 2 / Real.exp 1)

def coeffs (F : ℂ → ℂ) (k : ℕ) : ℂ := iteratedDeriv k F 0 / (k.factorial : ℂ)
def res (F : ℂ → ℂ) (z : Disc) := F z.val

lemma mem {z : ℂ} : z ∈ Metric.ball (0 : ℂ) 1 ↔ ‖z‖ < 1 := by
  rw [Metric.mem_ball, dist_zero_right]

lemma emem {z : ℂ} : z ∈ Metric.eball (0 : ℂ) 1 ↔ ‖z‖ < 1 := by
  rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]

/-- Every holomorphic function on the open disk has such a coefficient sequence. -/
theorem of_holomorphic {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) :
    Series (coeffs F) (res F) := by
  intro z
  have h := Complex.hasSum_taylorSeries_on_ball hF (mem.mpr z.property)
  have h' : HasSum (fun k : ℕ => coeffs F k * z.val ^ k) (F z.val) := by
    convert h using 1
    funext k
    simp only [coeffs, smul_eq_mul, sub_zero, div_eq_mul_inv]
    ring
  exact h'.tendsto_sum_nat

lemma terms_zero {a : ℕ → ℂ} {F : ℂ → ℂ} (h : Series a (res F)) (z : Disc) :
    Tendsto (fun k => a k * z.val ^ k) atTop (𝓝 0) := by
  have ht := ((h z).comp (tendsto_add_atTop_nat 1)).sub (h z)
  simpa only [Function.comp_def, id_eq, Finset.sum_range_succ, add_sub_cancel_left, sub_self] using ht

/-- Partial-sum convergence at each real radius below one puts the entire disk
inside the disk of convergence. Uniqueness at zero identifies the coefficients
of the series for any extension of the disk function to the whole plane. -/
theorem of_series {a : ℕ → ℂ} {F : ℂ → ℂ} (h : Series a (res F)) :
    DifferentiableOn ℂ F (Metric.ball 0 1) ∧ a = coeffs F := by
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have rad : 1 ≤ p.radius := by
    by_contra! ht
    obtain ⟨r, hr, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ht
    let z : ℂ := Complex.ofReal (NNReal.toReal r)
    have he : ‖z‖ = NNReal.toReal r := Complex.norm_of_nonneg r.2
    have hz : ‖z‖ < 1 := by
      rw [he]
      exact_mod_cast (ENNReal.coe_lt_one_iff.mp hr')
    have t := (terms_zero h ⟨_, hz⟩).norm
    apply hr.not_ge
    apply p.le_radius_of_tendsto (l := 0)
    simpa only [p, FormalMultilinearSeries.ofScalars_norm, norm_mul,
      norm_pow, he, norm_zero] using t
  have hp : HasFPowerSeriesOnBall F p 0 1 := by
    refine ⟨rad, zero_lt_one, ?_⟩
    intro z hz
    have hu := (p.summable (Metric.eball_subset_eball rad hz)).hasSum
    have t : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, p k (fun _ => z))
        atTop (𝓝 (F (0 + z))) := by
      simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, res, zero_add]
        using h ⟨z, emem.mp hz⟩
    rw [← tendsto_nhds_unique hu.tendsto_sum_nat t]
    exact hu
  constructor
  · have he : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
      ext
      rw [emem, mem]
    rw [← he]
    exact hp.differentiableOn
  · apply FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    exact hp.hasFPowerSeriesAt.eq_formalMultilinearSeries hp.analyticAt.hasFPowerSeriesAt

def extend (f : Disc → ℂ) (z : ℂ) : ℂ := if hz : ‖z‖ < 1 then f ⟨z, hz⟩ else 0

lemma res_extend (f : Disc → ℂ) : res (extend f) = f := by
  funext z
  simp [res, extend, z.property]

end Independent
