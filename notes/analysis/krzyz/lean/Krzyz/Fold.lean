module

public import Krzyz.Deficit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Integrating translates in the inverse phase argument

In the integration step the real boundary trace attached to
an interval and all its integer translates are paired with one periodic
test function. Absolute integrability on the line suffices for folding the
series onto a period. The period may include either, both or neither endpoint.
The last step uses (3) and (5) as hypotheses.
-/

open Set MeasureTheory
open scoped BigOperators ENNReal

@[expose] public section
noncomputable section
namespace Krzyz.Period

section Translates

variable {T c : ℝ} {s : Set ℝ}

/-- The integral of all absolute translates on one period is exactly
the whole-line integral. The cells are disjoint up to their endpoints. -/
theorem tsum_lintegral_translates (hT : 0 < T) (hs : s =ᵐ[volume] Ioc c (c + T))
    (f : ℝ → ℝ≥0∞) :
    (∑' k : ℤ, ∫⁻ x in s, f (x - k • T)) = ∫⁻ x, f x := by
  let e : ℤ ≃ AddSubgroup.zmultiples T :=
    Equiv.ofInjective (fun k : ℤ => k • T) (zsmul_left_strictMono hT).injective
  rw [Measure.restrict_congr_set hs, (isAddFundamentalDomain_Ioc hT c volume).lintegral_eq_tsum' f,
    ← e.tsum_eq]
  apply tsum_congr
  intro k
  change (∫⁻ x in Ioc c (c + T), f (x - k • T)) =
    ∫⁻ x in Ioc c (c + T), f (-(k • T) + x)
  simp_rw [sub_eq_add_neg, add_comm _ (-(k • T))]

variable {E : Type*} [NormedAddCommGroup E] {h : ℝ → E}

/-- Unfold a sum of integrals of translates to the whole line. -/
theorem tsum_integral_translates [NormedSpace ℝ E] (hT : 0 < T) (hs : s =ᵐ[volume] Ioc c (c + T))
    (hh : Integrable h) :
    (∑' k : ℤ, ∫ x in s, h (x - k • T)) = ∫ x, h x := by
  let e : ℤ ≃ AddSubgroup.zmultiples T :=
    Equiv.ofInjective (fun k : ℤ => k • T) (zsmul_left_strictMono hT).injective
  rw [Measure.restrict_congr_set hs, (isAddFundamentalDomain_Ioc hT c volume).integral_eq_tsum' h hh,
    ← e.tsum_eq]
  apply tsum_congr
  intro k
  change (∫ x in Ioc c (c + T), h (x - k • T)) =
    ∫ x in Ioc c (c + T), h (-(k • T) + x)
  simp_rw [sub_eq_add_neg, add_comm _ (-(k • T))]

private lemma measurable_translate (hh : Integrable h) (k : ℤ) :
    AEStronglyMeasurable (fun x => h (x - k • T)) (volume.restrict s) :=
  ((measurePreserving_sub_right volume (k • T)).integrable_comp_of_integrable hh
    |>.integrableOn (s := s)).aestronglyMeasurable

/-- Tonelli's identity for the absolute series, with no condition
on the values of the traces at particular exceptional points. -/
theorem lintegral_tsum_enorm_translates (hT : 0 < T) (hs : s =ᵐ[volume] Ioc c (c + T))
    (hh : Integrable h) :
    (∫⁻ x in s, ∑' k : ℤ, ‖h (x - k • T)‖ₑ) = ∫⁻ x, ‖h x‖ₑ := by
  rw [lintegral_tsum (fun k : ℤ => (measurable_translate (s := s) (T := T) hh k).enorm)]
  exact tsum_lintegral_translates hT hs (fun x => ‖h x‖ₑ)

/-- The folded series converges absolutely almost everywhere. -/
theorem ae_summable_norm_translates (hT : 0 < T) (hs : s =ᵐ[volume] Ioc c (c + T))
    (hh : Integrable h) :
    ∀ᵐ x ∂volume.restrict s, Summable (fun k : ℤ => ‖h (x - k • T)‖) := by
  have hi : (∫⁻ x in s, ∑' k : ℤ, ‖h (x - k • T)‖ₑ) < ∞ := by
    rw [lintegral_tsum_enorm_translates hT hs hh]
    exact hh.2
  have hm : AEMeasurable (fun x => ∑' k : ℤ, ‖h (x - k • T)‖ₑ) (volume.restrict s) :=
    AEMeasurable.tsum (fun k : ℤ =>
      (measurable_translate (s := s) (T := T) hh k).enorm)
  exact (ae_lt_top' hm hi.ne).mono fun _ hx => tsum_enorm_ne_top_iff_summable_norm.mp hx.ne

/-- The periodization of any integrable trace is integrable on a period. -/
theorem integrableOn_tsum_translates [CompleteSpace E] (hT : 0 < T)
    (hs : s =ᵐ[volume] Ioc c (c + T)) (hh : Integrable h) :
    IntegrableOn (fun x => ∑' k : ℤ, h (x - k • T)) s := by
  refine ⟨AEStronglyMeasurable.tsum (fun k : ℤ =>
    measurable_translate (s := s) (T := T) hh k), ?_⟩
  calc
    (∫⁻ x in s, ‖∑' k : ℤ, h (x - k • T)‖ₑ) ≤
        (∫⁻ x in s, ∑' k : ℤ, ‖h (x - k • T)‖ₑ) :=
      lintegral_mono fun _ => enorm_tsum_le_tsum_enorm
    _ = ∫⁻ x, ‖h x‖ₑ := lintegral_tsum_enorm_translates hT hs hh
    _ < ∞ := hh.2

/-- Integration over a period unfolds the series of translates. -/
theorem integral_tsum_translates [NormedSpace ℝ E] [CompleteSpace E] (hT : 0 < T)
    (hs : s =ᵐ[volume] Ioc c (c + T)) (hh : Integrable h) :
    (∫ x in s, ∑' k : ℤ, h (x - k • T)) = ∫ x, h x := by
  rw [integral_tsum (fun k : ℤ => measurable_translate (s := s) (T := T) hh k)]
  · exact tsum_integral_translates hT hs hh
  · rw [tsum_lintegral_translates hT hs (fun x => ‖h x‖ₑ)]
    exact (show (∫⁻ x, ‖h x‖ₑ) < ∞ from hh.2).ne

/-- Absolute convergence holds almost everywhere on the whole line
by applying the preceding result on a countable cover. -/
theorem ae_summable_norm_translates_line (hT : 0 < T) (hh : Integrable h) :
    ∀ᵐ x, Summable (fun k : ℤ => ‖h (x - k • T)‖) := by
  have hall : ∀ᵐ x, ∀ m : ℤ, x ∈ Ioc (m • T) (m • T + T) →
      Summable (fun k : ℤ => ‖h (x - k • T)‖) := by
    refine ae_all_iff.mpr fun m => (ae_restrict_iff' measurableSet_Ioc).mp ?_
    exact ae_summable_norm_translates hT (Filter.EventuallyEq.refl _ _) hh
  refine hall.mono fun x hx => ?_
  obtain ⟨m, hm, _⟩ := existsUnique_sub_zsmul_mem_Ioc hT x 0
  rw [mem_Ioc, zero_add, sub_pos, sub_le_iff_le_add, add_comm T] at hm
  exact hx m hm

/-- Group the sum over all intervals into a sum over representatives
and an inner series over their translates. -/
theorem ae_tsum_all_translates [CompleteSpace E] {ι : Type*} [Fintype ι]
    {g : ι → ℝ → E} (hT : 0 < T) (hi : ∀ i, Integrable (g i)) :
    ∀ᵐ x, (∑' b : ι × ℤ, g b.1 (x - b.2 • T)) = ∑ i, ∑' k : ℤ, g i (x - k • T) := by
  have hall : ∀ᵐ x, ∀ i, Summable (fun k : ℤ => ‖g i (x - k • T)‖) :=
    ae_all_iff.mpr fun i => ae_summable_norm_translates_line hT (hi i)
  refine hall.mono fun x hx => ?_
  have hsum : Summable (fun b : ι × ℤ => g b.1 (x - b.2 • T)) := by
    apply Summable.of_norm
    exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨hx, (hasSum_fintype _).summable⟩
  rw [hsum.tsum_prod, tsum_fintype]

/-- The ungrouped form of (3) off any countable set supplies the
almost-everywhere grouped identity needed on the line. -/
theorem ae_density_of_ungrouped {ι : Type*} [Fintype ι] {ρ : ℝ → ℝ}
    {g : ι → ℝ → ℝ} {bad : Set ℝ} (hT : 0 < T) (hi : ∀ i, Integrable (g i))
    (hb : bad.Countable)
    (hd : ∀ x ∉ bad, ρ x + ∑' b : ι × ℤ, g b.1 (x - b.2 • T) = 1) :
    ∀ᵐ x, ρ x + ∑ i, ∑' k : ℤ, g i (x - k • T) = 1 := by
  refine ((ae_tsum_all_translates hT hi).and (hb.ae_notMem volume)).mono fun x hx => ?_
  rw [← hx.1]
  exact hd x hx.2

end Translates

section PeriodicTest

variable {T c : ℝ} {s : Set ℝ} {f h : ℝ → ℝ}

/-- Continuous periodic factors preserve integrability, including on restrictions. -/
theorem integrable_periodic_mul {μ : Measure ℝ} (hT : 0 < T) (hc : Continuous f)
    (hp : Function.Periodic f T) (hh : Integrable h μ) :
    Integrable (fun x => f x * h x) μ := by
  obtain ⟨C, hC⟩ := (hp.isBounded_of_continuous hT.ne' hc).exists_norm_le
  exact hh.bdd_mul hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hC _ (mem_range_self x))

/-- A periodic test function can be moved through the sum of translates. -/
theorem integral_mul_tsum_translates (hT : 0 < T) (hs : s =ᵐ[volume] Ioc c (c + T))
    (hc : Continuous f) (hp : Function.Periodic f T) (hh : Integrable h) :
    (∫ x in s, f x * ∑' k : ℤ, h (x - k • T)) = ∫ x, f x * h x := by
  rw [← integral_tsum_translates hT hs (integrable_periodic_mul hT hc hp hh)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  rw [← tsum_mul_left]
  exact tsum_congr fun k => by rw [(hp.zsmul k).sub_eq x]

end PeriodicTest

section Density

variable {N : ℕ} (p : Period N) {T c : ℝ} {h : Fin N → ℝ → ℝ}

/-- Equation (3) with traces indexed by one representative per orbit.
The exceptional null set may contain all translated endpoints. -/
def DensityIdentity (T : ℝ) (h : Fin N → ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂volume.restrict p.domain, p.ρ x + ∑ i, ∑' k : ℤ, h i (x - k • T) = 1

theorem densityIdentity_of_countable {bad : Set ℝ} (hb : bad.Countable)
    (hd : ∀ x ∈ p.domain, x ∉ bad → p.ρ x + ∑ i, ∑' k : ℤ, h i (x - k • T) = 1) :
    p.DensityIdentity T h :=
  (ae_restrict_iff' p.measurable).2
    ((hb.ae_notMem volume).mono fun x hx hdom => hd x hdom hx)

/-- Integrability of the density follows from (3) and integrable traces. -/
theorem integrableOn_density_of_translates (hT : 0 < T)
    (hs : p.domain =ᵐ[volume] Ioc c (c + T)) (hi : ∀ i, Integrable (h i))
    (hd : p.DensityIdentity T h) : IntegrableOn p.ρ p.domain := by
  have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) p.domain := by
    rw [IntegrableOn, Measure.restrict_congr_set hs]
    exact integrable_const _
  have hsum := integrable_finsetSum Finset.univ
    (fun i _ => integrableOn_tsum_translates hT hs (hi i))
  exact (hone.sub hsum).congr (hd.mono fun _ hx => (eq_sub_iff_add_eq.mpr hx).symm)

/-- In particular the integral of ρ F appearing in the balance is genuine. -/
theorem integrableOn_density_mul_F (hT : 0 < T) (hc : Continuous p.F)
    (hp : Function.Periodic p.F T) (hr : IntegrableOn p.ρ p.domain) :
    IntegrableOn (fun x => p.ρ x * p.F x) p.domain := by
  simp_rw [mul_comm (p.ρ _)]
  exact integrable_periodic_mul hT hc hp hr

/-- Integrate the density identity against F and unfold each orbit.
This step is independent of the exterior kernel formula. -/
theorem integral_eq_sum_of_translates (hT : 0 < T)
    (hs : p.domain =ᵐ[volume] Ioc c (c + T)) (hc : Continuous p.F)
    (hp : Function.Periodic p.F T) (hi : ∀ i, Integrable (h i))
    (hd : p.DensityIdentity T h) :
    (∫ x in p.domain, p.F x) = (∫ x in p.domain, p.ρ x * p.F x) +
      ∑ i, ∫ x, p.F x * h i x := by
  let g : Fin N → ℝ → ℝ := fun i x => p.F x * ∑' k : ℤ, h i (x - k • T)
  have hg (i : Fin N) : IntegrableOn (g i) p.domain :=
    integrable_periodic_mul hT hc hp (integrableOn_tsum_translates hT hs (hi i))
  have hr := p.integrableOn_density_mul_F hT hc hp
    (p.integrableOn_density_of_translates hT hs hi hd)
  calc
    _ = ∫ x in p.domain, p.ρ x * p.F x + ∑ i, g i x := by
      apply integral_congr_ae
      refine hd.mono fun x hx => ?_
      dsimp only [g]
      rw [← Finset.mul_sum, mul_comm (p.ρ x), ← mul_add, hx, mul_one]
    _ = _ := by
      rw [integral_add hr (integrable_finsetSum Finset.univ fun i _ => hg i),
        integral_finsetSum Finset.univ fun i _ => hg i]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
        integral_mul_tsum_translates hT hs hc hp (hi i))

/-- Equation (5) on each representative interval. -/
def TracePairing (h : Fin N → ℝ → ℝ) : Prop :=
  ∀ i, (∫ x, p.F x * h i x) = ∫ x in p.pieces i, p.ρ x * (p.F x - p.H i x)

/-- Equations (3) and (5) imply the balance field of `Moments`. -/
theorem balance_of_translates (hT : 0 < T) (hs : p.domain =ᵐ[volume] Ioc c (c + T))
    (hc : Continuous p.F) (hp : Function.Periodic p.F T) (hi : ∀ i, Integrable (h i))
    (hd : p.DensityIdentity T h) (hj : p.TracePairing h) :
    (∫ x in p.domain, p.F x) = (∫ x in p.domain, p.ρ x * p.F x) +
      ∑ i, ∫ x in p.pieces i, p.ρ x * (p.F x - p.H i x) := by
  rw [p.integral_eq_sum_of_translates hT hs hc hp hi hd]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => hj i)

/-- Testing (3) away from every integer translate of a countable set
suffices. In particular the exceptional set in one period can be finite. -/
theorem densityIdentity_of_translated_exceptions {bad : Set ℝ} (hb : bad.Countable)
    (hd : ∀ x ∈ p.domain, (∀ k : ℤ, x - k • T ∉ bad) →
      p.ρ x + ∑ i, ∑' k : ℤ, h i (x - k • T) = 1) : p.DensityIdentity T h := by
  apply p.densityIdentity_of_countable (bad := ⋃ k : ℤ, (fun x => x + k • T) '' bad)
    (countable_iUnion fun _ => hb.image _)
  intro x hx hx'
  apply hd x hx
  intro k hbad
  exact hx' (mem_iUnion.mpr ⟨k, x - k • T, hbad, sub_add_cancel _ _⟩)

/-- If the correction H is continuous and bounded on its open interval,
then its contribution is integrable. No endpoint extension is needed. -/
theorem integrableOn_correction (hr : IntegrableOn p.ρ p.domain)
    (hf : IntegrableOn (fun x => p.ρ x * p.F x) p.domain) (i : Fin N)
    (hc : ContinuousOn (p.H i) (p.pieces i))
    (hb : ∃ C, ∀ x ∈ p.pieces i, ‖p.H i x‖ ≤ C) :
    IntegrableOn (fun x => p.ρ x * (p.F x - p.H i x)) (p.pieces i) := by
  obtain ⟨C, hC⟩ := hb
  have hm := (p.isOpen i).measurableSet
  have hH : IntegrableOn (fun x => p.ρ x * p.H i x) (p.pieces i) :=
    (hr.mono_set (p.inside i)).mul_bdd (hc.aestronglyMeasurable hm)
      ((ae_restrict_mem hm).mono hC)
  simp_rw [mul_sub]
  exact (hf.mono_set (p.inside i)).sub hH

/-- After the coefficient and model mean computations, (3) and (5)
give all of `Moments`. The correction integrability hypothesis can also
be supplied by `integrableOn_correction`. -/
theorem moments_of_translates {n : ℕ} {M : ℝ} (hT : 0 < T)
    (hs : p.domain =ᵐ[volume] Ioc c (c + T)) (hc : Continuous p.F)
    (hp : Function.Periodic p.F T) (hi : ∀ i, Integrable (h i))
    (hd : p.DensityIdentity T h) (hj : p.TracePairing h)
    (hcor : ∀ i, IntegrableOn (fun x => p.ρ x * (p.F x - p.H i x)) (p.pieces i))
    (hmean : (∫ x in p.domain, p.F x) = 2 * Real.pi * (n : ℝ) / Real.exp 1)
    (hcoeff : (∫ x in p.domain, p.ρ x * Real.cos x) = -(Real.pi * (n : ℝ) * M)) :
    p.Moments n M := by
  have hr := p.integrableOn_density_of_translates hT hs hi hd
  have hf := p.integrableOn_density_mul_F hT hc hp hr
  have hcos : IntegrableOn (fun x => p.ρ x * Real.cos x) p.domain :=
    hr.mul_bdd Real.continuous_cos.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa using Real.abs_cos_le_one x)
  refine ⟨?_, hcos, hcor, hmean, hcoeff, p.balance_of_translates hT hs hc hp hi hd hj⟩
  have e : (fun x => p.ρ x * p.ψ x) = fun x => p.ρ x * p.F x + p.ρ x * Real.cos x := by
    funext x
    rw [← mul_add, F, sub_add_cancel]
  rw [e]
  exact hf.add hcos

end Density

section Shift

variable {T c : ℝ} {s : Set ℝ}

/-- The periodized trace has the asserted period even if the values
at exceptional points are defined using the default value of `tsum`. -/
theorem periodic_tsum_translates {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (T : ℝ) (h : ℝ → E) : Function.Periodic (fun x => ∑' k : ℤ, h (x - k • T)) T := by
  intro x
  refine Eq.trans ?_ ((Equiv.subRight (1 : ℤ)).tsum_eq (fun k : ℤ => h (x - k • T)))
  apply tsum_congr
  intro k
  change h (x + T - k • T) = h (x - (k - 1) • T)
  rw [sub_smul, one_smul, sub_sub_eq_add_sub]

/-- Shift the period cut of a function which agrees almost everywhere
with a periodic function. -/
theorem setIntegral_eq_of_periodic_ae {f g : ℝ → ℝ} (hT : 0 ≤ T)
    (hs : s =ᵐ[volume] Ioc c (c + T)) (hfg : f =ᵐ[volume] g)
    (hg : Function.Periodic g T) :
    (∫ x in s, f x) = ∫ x in (0 : ℝ)..T, f x := by
  rw [Measure.restrict_congr_set hs, ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hT),
    intervalIntegral.integral_congr_ae_restrict (hfg.restrict), hg.intervalIntegral_add_eq c 0,
    zero_add]
  exact intervalIntegral.integral_congr_ae_restrict hfg.symm.restrict

/-- If (3) holds on the line off a null set, then the integral in (1)
can be shifted to the chosen cut. The values assigned to ρ at endpoints
need not respect periodicity. -/
theorem integral_density_mul_of_periodic {N : ℕ} {h : Fin N → ℝ → ℝ} {ρ g : ℝ → ℝ}
    (hT : 0 ≤ T) (hs : s =ᵐ[volume] Ioc c (c + T))
    (hd : ∀ᵐ x, ρ x + ∑ i, ∑' k : ℤ, h i (x - k • T) = 1)
    (hg : Function.Periodic g T) :
    (∫ x in s, ρ x * g x) = ∫ x in (0 : ℝ)..T, ρ x * g x := by
  let r := fun x => 1 - ∑ i, ∑' k : ℤ, h i (x - k • T)
  have hr : Function.Periodic r T := by
    intro x
    exact congrArg (1 - ·) (Finset.sum_congr rfl fun i _ => periodic_tsum_translates T (h i) x)
  apply setIntegral_eq_of_periodic_ae hT hs _ (hr.mul hg)
  exact hd.mono fun x hx => congrArg (· * g x) (eq_sub_iff_add_eq.mpr hx)

/-- The model computation on a single short period supplies the integral
on every interval of length 2πn. -/
theorem mean_of_short_period {n : ℕ} {f : ℝ → ℝ}
    (hs : s =ᵐ[volume] Ioc c (c + 2 * Real.pi * n)) (hc : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi))
    (hm : (∫ x in (0 : ℝ)..2 * Real.pi, f x) = 2 * Real.pi / Real.exp 1) :
    (∫ x in s, f x) = 2 * Real.pi * (n : ℝ) / Real.exp 1 := by
  have e : (n : ℤ) • (2 * Real.pi) = 2 * Real.pi * n := by
    rw [zsmul_eq_mul, Int.cast_natCast, mul_comm]
  have hp' := hp.zsmul n
  rw [e] at hp'
  rw [setIntegral_eq_of_periodic_ae (by positivity) hs (Filter.EventuallyEq.refl _ _) hp']
  have h := hp.intervalIntegral_add_zsmul_eq n 0 (fun a b => hc.intervalIntegrable a b)
  rw [e, zero_add, zero_add, hm, zsmul_eq_mul, Int.cast_natCast] at h
  rw [h]
  ring

end Shift

/-- Assemble all the moments using the original integration limits in (1)
and the model mean in §4. The density equation (3) is used almost everywhere
on the line, so the cut can be placed at any zero of the boundary height.
The hypotheses (1), (3), (5), the short-period mean and the analytic bounds
on traces and corrections remain separate obligations. -/
theorem moments_of_short_period {N n : ℕ} (p : Period N) {c M : ℝ}
    {h : Fin N → ℝ → ℝ} (hn : 1 ≤ n)
    (hs : p.domain =ᵐ[volume] Ioc c (c + 2 * Real.pi * n))
    (hc : Continuous p.F) (hp : Function.Periodic p.F (2 * Real.pi))
    (hi : ∀ i, Integrable (h i))
    (hd : ∀ᵐ x, p.ρ x + ∑ i, ∑' k : ℤ, h i (x - k • (2 * Real.pi * n)) = 1)
    (hj : p.TracePairing h)
    (hH : ∀ i, ContinuousOn (p.H i) (p.pieces i))
    (hb : ∀ i, ∃ C, ∀ x ∈ p.pieces i, ‖p.H i x‖ ≤ C)
    (hmean : (∫ x in (0 : ℝ)..2 * Real.pi, p.F x) = 2 * Real.pi / Real.exp 1)
    (hcoeff : (∫ x in (0 : ℝ)..2 * Real.pi * n, p.ρ x * Real.cos x) =
      -(Real.pi * (n : ℝ) * M)) : p.Moments n M := by
  have hT : 0 < 2 * Real.pi * n := by positivity
  have hper : Function.Periodic p.F (2 * Real.pi * n) := by
    simpa only [nsmul_eq_mul, mul_comm (n : ℝ)] using hp.nsmul n
  have hcos : Function.Periodic Real.cos (2 * Real.pi * n) := by
    simpa only [nsmul_eq_mul, mul_comm (n : ℝ)] using Real.cos_periodic.nsmul n
  have hd' : p.DensityIdentity (2 * Real.pi * n) h := ae_restrict_of_ae hd
  have hr := p.integrableOn_density_of_translates hT hs hi hd'
  have hf := p.integrableOn_density_mul_F hT hc hper hr
  exact p.moments_of_translates hT hs hc hper hi hd' hj
    (fun i => p.integrableOn_correction hr hf i (hH i) (hb i))
    (mean_of_short_period hs hc hp hmean)
    ((integral_density_mul_of_periodic hT.le hs hd hcos).trans hcoeff)

end Krzyz.Period
