module

public import Krzyz.TraceData
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Field.Approximation

open Complex Filter Topology Metric Set
open scoped ComplexConjugate
@[expose] public section
noncomputable section
namespace Krzyz.Trace

variable {N : ℕ}

private lemma denom_ne (v z : ℂ) (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) : 1 - v * z ≠ 0 := by
  intro h
  have h' : v * z = 1 := sub_eq_zero.mp h |>.symm
  have hn := congrArg norm h'
  rw [norm_mul, hv, one_mul, norm_one] at hn
  exact (ne_of_lt hz) hn

private theorem no_zero_limit_local
    (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hDiff : ∀ k, DiffContOnCl ℂ (F k) (ball c r))
    (hFn : ∀ᶠ k : ℕ in atTop, ∀ z ∈ closedBall c r, F k z ≠ 0)
    (hfc : ContinuousOn f (sphere c r))
    (hfs : ∀ z ∈ sphere c r, f z ≠ 0)
    (hconv : TendstoUniformlyOn F f atTop (sphere c r))
    (hc : Tendsto (fun k => F k c) atTop (𝓝 (0 : ℂ))) : False := by
  have hne : (sphere c r).Nonempty := by
    refine ⟨c + (r : ℂ), ?_⟩
    simp [Complex.norm_real, abs_of_pos hr]
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere c r).exists_isMinOn hne hfc.norm
  have hwpos : 0 < ‖f w‖ := norm_pos_iff.mpr (hfs w hw)
  have hlower : ∀ z ∈ sphere c r, ‖f w‖ ≤ ‖f z‖ := fun z hz => hmin hz
  have hε : 0 < ‖f w‖ / 2 := half_pos hwpos
  have hevent : ∀ᶠ k : ℕ in atTop, ∀ z ∈ sphere c r,
      dist (f z) (F k z) < ‖f w‖ / 2 :=
    Metric.tendstoUniformlyOn_iff.mp hconv _ hε
  have hevent0 : ∀ᶠ k : ℕ in atTop, ‖F k c‖ < ‖f w‖ / 2 := by
    simpa using hc.norm.eventually (eventually_lt_nhds (by simpa using hε))
  obtain ⟨k, ⟨hk, hk0⟩, hkF⟩ := ((hevent.and hevent0).and hFn).exists
  have hkbound : ∀ z ∈ sphere c r, ‖f w‖ / 2 ≤ ‖F k z‖ := by
    intro z hz
    have ht := hk z hz
    have htri : ‖f z‖ ≤ ‖f z - F k z‖ + ‖F k z‖ := by
      calc
        ‖f z‖ = ‖(f z - F k z) + F k z‖ := by simp
        _ ≤ _ := norm_add_le _ _
    rw [dist_eq_norm] at ht
    linarith [hlower z hz]
  have hkinv : ∀ z ∈ sphere c r, ‖(F k z)⁻¹‖ ≤ (‖f w‖ / 2)⁻¹ := by
    intro z hz
    rw [norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hε (hkbound z hz)
  have hfront : ∀ z ∈ frontier (ball c r), ‖(F k z)⁻¹‖ ≤ (‖f w‖ / 2)⁻¹ := by
    simpa [frontier_ball c hr.ne'] using hkinv
  have hcenter := Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := ball c r) isBounded_ball ((hDiff k).inv (by
      simpa [closure_ball c hr.ne'] using hkF)) hfront
      (z := c) (by simp [closure_ball c hr.ne', mem_closedBall, hr.le])
  have hn := norm_mul_le (F k c) (F k c)⁻¹
  rw [mul_inv_cancel₀ (hkF c (by simp [mem_closedBall, hr.le])), norm_one] at hn
  have : ‖F k c‖ * (‖f w‖ / 2)⁻¹ < 1 := by
    calc
      _ < (‖f w‖ / 2) * (‖f w‖ / 2)⁻¹ :=
        mul_lt_mul_of_pos_right hk0 (inv_pos.mpr hε)
      _ = 1 := mul_inv_cancel₀ hε.ne'
  have hn' := hn.trans (mul_le_mul_of_nonneg_left hcenter (norm_nonneg (F k c)))
  exact not_lt_of_ge hn' this

private abbrev Param (N : ℕ) := {p : (Fin N → ℂ) × (Fin N → ℝ) // ∀ j, ‖p.1 j‖ = 1}
private abbrev Disk := {z : ℂ // ‖z‖ < 1}

private lemma U_joint_continuous (j : Fin N) :
    Continuous (fun p : Param N × Disk => U (p.1.1.1 j) p.2.1) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hv : ‖p.1.1.1 j‖ = 1 := p.1.2 j
  have hz : ‖p.2.1‖ < 1 := p.2.2
  have hd := denom_ne (p.1.1.1 j) p.2.1 hv hz
  unfold U
  exact (by fun_prop : ContinuousAt (fun p : Param N × Disk => -2 * (p.1.1.1 j * p.2.1)) p).div
    (by fun_prop : ContinuousAt (fun p : Param N × Disk => (1 - p.1.1.1 j * p.2.1)^2) p)
    (pow_ne_zero _ hd)

private lemma A_joint_continuous (n : ℕ) :
    Continuous (fun p : Param N × Disk => A n p.1.1.1 p.1.1.2 p.2.1) := by
  unfold A
  apply Continuous.sub
  · apply continuous_finsetSum
    intro j hj
    exact (by fun_prop : Continuous (fun p : Param N × Disk => (p.1.1.2 j : ℂ))).mul
      (U_joint_continuous j)
  · fun_prop

private lemma A_uniform_on_compact (n : ℕ) (K : Set ℂ) (hKc : IsCompact K)
    (hK : ∀ z ∈ K, ‖z‖ < 1)
    (vseq : ℕ → Fin N → ℂ) (mseq : ℕ → Fin N → ℝ)
    (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hu_seq : ∀ k j, ‖vseq k j‖ = 1) (hu : ∀ j, ‖v j‖ = 1)
    (hv : ∀ j, Tendsto (fun k => vseq k j) atTop (𝓝 (v j)))
    (hm : ∀ j, Tendsto (fun k => mseq k j) atTop (𝓝 (m j))) :
    TendstoUniformlyOn (fun k z => A n (vseq k) (mseq k) z) (A n v m) atTop K := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  let e : K → Disk := fun z => ⟨z.1, hK z.1 z.2⟩
  have he : Continuous e := by
    exact continuous_subtype_val.subtype_mk _
  have hJ : Continuous (fun q : Param N × K => A n q.1.1.1 q.1.1.2 q.2.1) := by
    exact (A_joint_continuous n).comp (continuous_fst.prodMk (he.comp continuous_snd))
  let G : Param N → C(K, ℂ) := fun p =>
    ⟨fun z => A n p.1.1 p.1.2 z.1,
      hJ.comp (continuous_const.prodMk continuous_id)⟩
  have hG : Continuous G := ContinuousMap.continuous_of_continuous_uncurry G hJ
  let ps : ℕ → Param N := fun k => ⟨(vseq k, mseq k), hu_seq k⟩
  let p : Param N := ⟨(v, m), hu⟩
  have hps : Tendsto ps atTop (𝓝 p) := by
    apply tendsto_subtype_rng.mpr
    simpa only [ps, p, nhds_prod_eq] using (tendsto_pi_nhds.mpr hv).prodMk (tendsto_pi_nhds.mpr hm)
  have hGlim : Tendsto (fun k => G (ps k)) atTop (𝓝 (G p)) :=
    hG.continuousAt.tendsto.comp hps
  have hU := ContinuousMap.tendsto_iff_tendstoUniformly.mp hGlim
  simpa [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe, Function.comp_def, G, ps, p] using hU

private lemma U_differentiableOn (v : ℂ) (hv : ‖v‖ = 1) :
    DifferentiableOn ℂ (U v) (ball 0 1) := by
  intro z hz
  have hz' : ‖z‖ < 1 := by simpa using hz
  have hd := denom_ne v z hv hz'
  unfold U
  exact (by fun_prop : DifferentiableAt ℂ (fun z => -2 * (v * z)) z).div
    (by fun_prop : DifferentiableAt ℂ (fun z => (1 - v * z)^2) z)
    (pow_ne_zero _ hd) |>.differentiableWithinAt

private lemma A_differentiableOn (n : ℕ) (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hv : ∀ j, ‖v j‖ = 1) : DifferentiableOn ℂ (A n v m) (ball 0 1) := by
  unfold A
  apply DifferentiableOn.sub
  · have hsum : DifferentiableOn ℂ
        (∑ j : Fin N, fun z : ℂ => (m j : ℂ) * U (v j) z) (ball 0 1) := by
      apply DifferentiableOn.sum
      intro j hj
      exact (differentiableOn_const _).mul (U_differentiableOn (v j) (hv j))
    convert hsum using 1
    ext z
    simp [Finset.sum_apply]
  · fun_prop

private lemma unit_limit (vseq : ℕ → Fin N → ℂ) (v : Fin N → ℂ)
    (hu_seq : ∀ k j, ‖vseq k j‖ = 1)
    (hv : ∀ j, Tendsto (fun k => vseq k j) atTop (𝓝 (v j))) :
    ∀ j, ‖v j‖ = 1 := by
  intro j
  have ha : Tendsto (fun k => ‖vseq k j‖) atTop (𝓝 ‖v j‖) := (hv j).norm
  have hb : Tendsto (fun k => ‖vseq k j‖) atTop (𝓝 (1 : ℝ)) := by
    simp [hu_seq]
  exact tendsto_nhds_unique ha hb

private lemma A_at_zero (n : ℕ) (v : Fin N → ℂ) (m : Fin N → ℝ) :
    A n v m 0 = -(n : ℂ) := by
  simp [A, U]

private lemma A_tendsto_at (n : ℕ) (vseq : ℕ → Fin N → ℂ)
    (mseq : ℕ → Fin N → ℝ) (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hu_seq : ∀ k j, ‖vseq k j‖ = 1) (hu : ∀ j, ‖v j‖ = 1)
    (hv : ∀ j, Tendsto (fun k => vseq k j) atTop (𝓝 (v j)))
    (hm : ∀ j, Tendsto (fun k => mseq k j) atTop (𝓝 (m j)))
    (z : ℂ) (hz : ‖z‖ < 1) :
    Tendsto (fun k => A n (vseq k) (mseq k) z) atTop (𝓝 (A n v m z)) := by
  have h := A_uniform_on_compact n ({z} : Set ℂ) isCompact_singleton
    (by intro w hw; rcases mem_singleton_iff.mp hw with rfl; exact hz)
    vseq mseq v m hu_seq hu hv hm
  exact tendstoUniformlyOn_singleton_iff_tendsto.mp h

/-- The no-interior-root condition survives pointwise limits of the finite atomic data. -/
theorem A_no_interior_zero_limit (n : ℕ) (hn : 1 ≤ n)
    (vseq : ℕ → Fin N → ℂ) (mseq : ℕ → Fin N → ℝ)
    (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hu_seq : ∀ k j, ‖vseq k j‖ = 1)
    (hv : ∀ j, Tendsto (fun k => vseq k j) atTop (𝓝 (v j)))
    (hm : ∀ j, Tendsto (fun k => mseq k j) atTop (𝓝 (m j)))
    (hno : ∀ᶠ k : ℕ in atTop, ∀ z : ℂ, ‖z‖ < 1 → A n (vseq k) (mseq k) z ≠ 0) :
    ∀ z : ℂ, ‖z‖ < 1 → A n v m z ≠ 0 := by
  have hu := unit_limit vseq v hu_seq hv
  have hdiff := A_differentiableOn n v m hu
  have han : AnalyticOnNhd ℂ (A n v m) (ball 0 1) :=
    hdiff.analyticOnNhd isOpen_ball
  intro c hc hc0
  have hcball : c ∈ ball (0 : ℂ) 1 := by simpa using hc
  rcases (han c hcball).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hcball hzero
    have hz : A n v m 0 = 0 := heq (by simp)
    rw [A_at_zero] at hz
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : n ≠ 0)
    exact hn0 (neg_eq_zero.mp hz)
  · have hne' := eventually_nhdsWithin_iff.mp hne
    obtain ⟨r0, hr0, hr0ball⟩ := Metric.mem_nhds_iff.mp hne'
    let r : ℝ := min (r0 / 2) ((1 - ‖c‖) / 2)
    have hr : 0 < r := lt_min (half_pos hr0) (half_pos (by linarith))
    have hrr0 : r < r0 := (min_le_left _ _).trans_lt (by linarith)
    have hrc : ‖c‖ + r < 1 := by dsimp [r]; linarith [min_le_right (r0 / 2) ((1 - ‖c‖) / 2)]
    have hclosed : closedBall c r ⊆ ball (0 : ℂ) 1 := by
      intro z hz
      have hzd : ‖z - c‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
      have htri : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by
        calc
          ‖z‖ = ‖(z - c) + c‖ := by simp
          _ ≤ _ := norm_add_le _ _
      have : ‖z‖ < 1 := by linarith
      simpa using this
    have hsph : sphere c r ⊆ ball (0 : ℂ) 1 :=
      (sphere_subset_closedBall).trans hclosed
    have hfs : ∀ z ∈ sphere c r, A n v m z ≠ 0 := by
      intro z hz
      have hdist : dist z c = r := hz
      have hzb : z ∈ ball c r0 := by simpa [mem_ball] using (hdist.symm ▸ hrr0)
      have hzc : z ≠ c := by
        intro h; subst z; simp at hdist; linarith
      exact hr0ball hzb hzc
    have hconv := A_uniform_on_compact n (sphere c r) (isCompact_sphere c r)
      (by intro z hz; simpa using hsph hz) vseq mseq v m hu_seq hu hv hm
    have hFn : ∀ᶠ k : ℕ in atTop, ∀ z ∈ closedBall c r,
        A n (vseq k) (mseq k) z ≠ 0 := by
      filter_upwards [hno] with k hk
      intro z hz
      exact hk z (by simpa using hclosed hz)
    have hD : ∀ k, DiffContOnCl ℂ (A n (vseq k) (mseq k)) (ball c r) := by
      intro k
      exact (A_differentiableOn n (vseq k) (mseq k) (hu_seq k)).diffContOnCl_ball hclosed
    have hcont : ContinuousOn (A n v m) (sphere c r) :=
      hdiff.continuousOn.mono hsph
    have hlim : Tendsto (fun k => A n (vseq k) (mseq k) c) atTop (𝓝 (0 : ℂ)) := by
      simpa [hc0] using A_tendsto_at n vseq mseq v m hu_seq hu hv hm c hc
    exact no_zero_limit_local (fun k => A n (vseq k) (mseq k)) (A n v m)
      c r hr hD hFn hcont hfs hconv hlim

private lemma U_reciprocal (w : ℂ) (hw : w ≠ 0) (hw1 : w ≠ 1) :
    (-2 * w⁻¹) / (1 - w⁻¹)^2 = (-2 * w) / (1 - w)^2 := by
  have hd : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  field_simp
  ring

private lemma U_star_reciprocal (v z : ℂ) (hv : ‖v‖ = 1)
    (hz : z ≠ 0) (hd : 1 - v * z ≠ 0) :
    U v (conj z)⁻¹ = conj (U v z) := by
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have hw0 : v * z ≠ 0 := mul_ne_zero hv0 hz
  have hw1 : v * z ≠ 1 := by intro h; exact hd (sub_eq_zero.mpr h.symm)
  have harg : v * (conj z)⁻¹ = (conj (v * z))⁻¹ := by
    rw [map_mul, mul_inv_rev, ← Complex.inv_eq_conj hv, inv_inv]
    exact mul_comm _ _
  rw [U, harg]
  have hrec := U_reciprocal (conj (v * z)) (by simpa using hw0)
    (by intro h; apply hw1; simpa using congrArg conj h)
  rw [hrec]
  simp [U, map_mul, map_ofNat]

theorem A_zero_norm_one (n : ℕ) (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hu : ∀ j, ‖v j‖ = 1)
    (hno : ∀ z : ℂ, ‖z‖ < 1 → A n v m z ≠ 0)
    (z : ℂ) (hz : A n v m z = 0) : ‖z‖ = 1 := by
  have hzge : 1 ≤ ‖z‖ := le_of_not_gt (fun h => hno z h hz)
  rcases lt_or_eq_of_le hzge with hgt | heq
  · have hz0 : z ≠ 0 := by
      intro h
      norm_num [h] at hgt
    have hzsmall : ‖(conj z)⁻¹‖ < 1 := by
      rw [norm_inv, norm_conj]
      exact (inv_lt_one₀ (by positivity)).mpr hgt
    have hd (j : Fin N) : 1 - v j * z ≠ 0 := by
      intro h
      have h' : v j * z = 1 := (sub_eq_zero.mp h).symm
      have hnorm := congrArg norm h'
      rw [norm_mul, hu j, one_mul, norm_one] at hnorm
      exact (ne_of_gt hgt) hnorm
    have hstar : A n v m (conj z)⁻¹ = conj (A n v m z) := by
      simp [A, U_star_reciprocal, hu, hz0, hd, map_sum, map_mul, map_sub, map_natCast]
    exfalso
    exact (hno _ hzsmall) (by rw [hstar, hz]; simp)
  · exact heq.symm

end Krzyz.Trace
