module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section
noncomputable section

open Set MeasureTheory intervalIntegral Real

namespace Krzyz.AbelPrefix

lemma integral_rational_kernel {A C : ℝ} (hA : 0 < A) (hC : 0 < C) :
    (∫ z in (-1 : ℝ)..1,
      2 / (((A + C) / 2) * (1 + z ^ 2) - (A - C) * z)) =
        π / Real.sqrt (A * C) := by
  let m : ℝ := (A + C) / 2
  let q : ℝ := Real.sqrt (A * C) / m
  let h : ℝ := (A - C) / (A + C)
  have hm : 0 < m := by dsimp [m]; linarith
  have hq : 0 < q := div_pos (Real.sqrt_pos.mpr (mul_pos hA hC)) hm
  have hAplusC : A + C ≠ 0 := ne_of_gt (add_pos hA hC)
  have hden : m ^ 2 - ((A - C) / 2) ^ 2 = A * C := by
    dsimp [m]
    ring
  have hcomp : ∀ z : ℝ,
      m * (1 + z ^ 2) - (A - C) * z = m * ((z - h) ^ 2 + q ^ 2) := by
    intro z
    dsimp [m, q, h]
    have hsq : (Real.sqrt (A * C)) ^ 2 = A * C := sq_sqrt (le_of_lt (mul_pos hA hC))
    field_simp
    nlinarith [hden, hsq]
  have hshift := (integral_inv_sq_add_sq (a := (-1 : ℝ) - h) (b := 1 - h) hq.ne')
  have hscale : (∫ z in (-1 : ℝ)..1, 2 / (m * ((z - h)^2 + q^2))) =
      2 / m * (q⁻¹ * (arctan ((1 - h) / q) - arctan ((-1 - h) / q))) := by
    rw [show (fun z : ℝ => 2 / (m * ((z - h)^2 + q^2)) : ℝ → ℝ) =
      (fun z => (2 / m) * ((z - h)^2 + q^2)⁻¹) by funext z; field_simp]
    rw [intervalIntegral.integral_const_mul]
    have htrans : (∫ z in (-1 : ℝ)..1, ((z - h)^2 + q^2)⁻¹) =
        ∫ y in (-1 : ℝ) - h..1 - h, (y ^ 2 + q ^ 2)⁻¹ := by
      exact integral_comp_sub_right (a := (-1 : ℝ)) (b := 1)
        (f := fun y : ℝ => (y ^ 2 + q ^ 2)⁻¹) h
    rw [htrans]
    have hs := congrArg (fun x : ℝ => (2 / m) * x) hshift
    simpa [add_comm] using hs
  have hrat : (∫ z in (-1 : ℝ)..1,
      2 / (m * (1 + z ^ 2) - (A - C) * z)) =
        2 / m * (q⁻¹ * (arctan ((1 - h) / q) - arctan ((-1 - h) / q))) := by
    calc
      (∫ z in (-1 : ℝ)..1, 2 / (m * (1 + z ^ 2) - (A - C) * z)) =
          ∫ z in (-1 : ℝ)..1, 2 / (m * ((z - h) ^ 2 + q ^ 2)) := by
            apply intervalIntegral.integral_congr_ae
            filter_upwards [] with z hz
            rw [hcomp z]
      _ = 2 / m * (q⁻¹ * (arctan ((1 - h) / q) - arctan ((-1 - h) / q))) := hscale
  have hratios : (1 - h) / q = Real.sqrt (C / A) ∧
      (-1 - h) / q = -Real.sqrt (A / C) := by
    have hsqrtAC : Real.sqrt (A * C) = Real.sqrt A * Real.sqrt C :=
      Real.sqrt_mul (le_of_lt hA) C
    constructor
    · dsimp [m, q, h]
      rw [Real.sqrt_div (le_of_lt hC) A, hsqrtAC]
      field_simp [hA.ne', hC.ne', hAplusC]
      nlinarith [sq_sqrt (le_of_lt hA), sq_sqrt (le_of_lt hC)]
    · dsimp [m, q, h]
      rw [Real.sqrt_div (le_of_lt hA) C, hsqrtAC]
      field_simp [hA.ne', hC.ne', hAplusC]
      nlinarith [sq_sqrt (le_of_lt hA), sq_sqrt (le_of_lt hC)]
  have hangle : arctan ((1 - h) / q) - arctan ((-1 - h) / q) = π / 2 := by
    rw [hratios.1, hratios.2, arctan_neg]
    have hroot : Real.sqrt (C / A) = (Real.sqrt (A / C))⁻¹ := by
      rw [Real.sqrt_div (le_of_lt hC) A, Real.sqrt_div (le_of_lt hA) C]
      field_simp [hA.ne', hC.ne']
    rw [hroot, arctan_inv_of_pos (Real.sqrt_pos.mpr (div_pos hA hC))]
    ring
  rw [hrat, hangle]
  dsimp [m, q]
  field_simp

lemma intervalIntegrable_kernel {t d b : ℝ} (htd : t < d) (hdb : d < b) :
    IntervalIntegrable
      (fun u : ℝ => 1 / ((b - u) * Real.sqrt (u - t) * Real.sqrt (d - u)))
      volume t d := by
  let r : ℝ := (d - t) / 2
  let c : ℝ := (t + d) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hbt : t < b := lt_trans htd hdb
  have hCheb := Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv
  have hscale : IntervalIntegrable
      (fun y : ℝ => Real.sqrt (1 - (y / r) ^ 2)⁻¹) volume (-r) r := by
    have := hCheb.comp_mul_left (c := r⁻¹)
    simpa [div_eq_mul_inv, inv_inv, hr.ne', mul_comm] using this
  have hshift : IntervalIntegrable
      (fun u : ℝ => Real.sqrt (1 - ((u - c) / r) ^ 2)⁻¹) volume t d := by
    have := hscale.comp_add_right (-c)
    have hc1 : c - r = t := by dsimp [c, r]; ring
    have hc2 : r + c = d := by dsimp [c, r]; ring
    rw [show t = c - r by rw [hc1], show d = r + c by rw [hc2]]
    simpa [sub_eq_add_neg, add_comm] using this
  have hcont : ContinuousOn (fun u : ℝ => (1 / r) * (b - u)⁻¹) (Set.uIcc t d) := by
    apply ContinuousOn.mul continuousOn_const
    apply (continuousOn_const.sub continuousOn_id).inv₀
    intro u hu
    have hucc : u ∈ Set.Icc t d := by
      simpa [Set.uIcc_of_le htd.le] using hu
    have hud : u ≤ d := hucc.2
    have hbu : 0 < b - u := by linarith
    exact ne_of_gt hbu
  have hmul := hshift.continuousOn_mul hcont
  apply hmul.congr_uIoo
  intro u hu
  have hu' : u ∈ Set.Ioo t d := by
    simpa [Set.uIoo_of_le htd.le] using hu
  have hut : t < u := hu'.1
  have huSub : 0 < u - t := sub_pos.mpr hut
  have hsqrt : Real.sqrt (u - t) * Real.sqrt (d - u) =
      r * Real.sqrt (1 - ((u - c) / r) ^ 2) := by
    have hsqrt_mul : Real.sqrt (u - t) * Real.sqrt (d - u) =
        Real.sqrt ((u - t) * (d - u)) := by
      rw [← Real.sqrt_mul (le_of_lt huSub)]
    have harg : (u - t) * (d - u) = r ^ 2 * (1 - ((u - c) / r) ^ 2) := by
      dsimp [r, c]
      field_simp
      ring
    rw [hsqrt_mul, harg, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs,
      abs_of_pos hr]
  change (1 / r * (b - u)⁻¹ * Real.sqrt (1 - ((u - c) / r) ^ 2)⁻¹) =
    1 / ((b - u) * Real.sqrt (u - t) * Real.sqrt (d - u))
  conv_rhs => rw [mul_assoc]
  rw [hsqrt]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

lemma integral_arcsine_kernel {m r : ℝ} (hr : 0 < r) (hmr : r < m) :
    (∫ x in (-1 : ℝ)..1, (m - r * x)⁻¹ * Real.sqrt (1 - x ^ 2)⁻¹) =
      ∫ z in (-1 : ℝ)..1, 2 / (m * (1 + z ^ 2) - 2 * r * z) := by
  let φ : ℝ → ℝ := fun z => 2 * z / (1 + z ^ 2)
  let g : ℝ → ℝ := fun x => (m - r * x)⁻¹ * Real.sqrt (1 - x ^ 2)⁻¹
  let q : ℝ → ℝ := fun z => 2 / (m * (1 + z ^ 2) - 2 * r * z)
  have hdenx : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < m - r * x := by
    intro x hx
    have hx1 : x ≤ 1 := hx.2
    nlinarith
  have hdencont0 : ContinuousOn (fun x : ℝ => (m - r * x)⁻¹) (Set.Icc (-1 : ℝ) 1) := by
    apply (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).inv₀
    intro x hx
    exact ne_of_gt (hdenx x hx)
  have hdencont : ContinuousOn (fun x : ℝ => (m - r * x)⁻¹) (Set.uIcc (-1 : ℝ) 1) := by
    apply hdencont0.mono
    simp
  have hcheb := Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv
  have hgint0 : IntervalIntegrable
      (fun x : ℝ => Real.sqrt (1 - x ^ 2)⁻¹ * (m - r * x)⁻¹) volume (-1) 1 := by
    simpa [mul_comm] using hcheb.continuousOn_mul hdencont
  have hgint : IntervalIntegrable g volume (-1) 1 := by
    simpa [g, mul_comm] using hgint0
  have hgcc : IntegrableOn g (Set.Icc (-1 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp hgint
  have hgcont : ContinuousOn g (Set.Ioo (-1 : ℝ) 1) := by
    have hrootcont : ContinuousOn
        (fun x : ℝ => Real.sqrt (1 - x ^ 2)⁻¹) (Set.Ioo (-1 : ℝ) 1) := by
      have hbase : ContinuousOn (fun x : ℝ => Real.sqrt (1 - x ^ 2))
          (Set.Ioo (-1 : ℝ) 1) := by fun_prop
      have hinv := hbase.inv₀ (by
        intro x hx
        have : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        exact (Real.sqrt_pos.mpr this).ne')
      convert hinv using 1
      ext x
      exact Real.sqrt_inv (1 - x ^ 2)
    have hleft : ContinuousOn (fun x : ℝ => (m - r * x)⁻¹) (Set.Ioo (-1 : ℝ) 1) :=
      hdencont0.mono Set.Ioo_subset_Icc_self
    exact hleft.mul hrootcont
  have hphi_cc : ∀ z ∈ Set.Icc (-1 : ℝ) 1, φ z ∈ Set.Icc (-1 : ℝ) 1 := by
    intro z hz
    have hden : 0 < 1 + z ^ 2 := by positivity
    constructor
    · rw [le_div_iff₀ hden]
      nlinarith [sq_nonneg (z + 1)]
    · rw [div_le_iff₀ hden]
      nlinarith [sq_nonneg (z - 1)]
  have hphi_oo : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, φ z ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro z hz
    have hden : 0 < 1 + z ^ 2 := by positivity
    constructor
    · rw [lt_div_iff₀ hden]
      have hzp : 0 < z + 1 := by linarith [hz.1]
      have hsq : 0 < (z + 1) ^ 2 := by positivity
      nlinarith
    · rw [div_lt_iff₀ hden]
      have hzm : z - 1 < 0 := by linarith [hz.2]
      have hsq : 0 < (z - 1) ^ 2 := by nlinarith [sq_nonneg (z - 1)]
      nlinarith
  have hderiv (z : ℝ) : HasDerivAt φ (2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2) z := by
    have hn : HasDerivAt (fun x : ℝ => 2 * x) 2 z := by
      simpa using (hasDerivAt_id z).const_mul 2
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * z) z := by
      change HasDerivAt (id ^ 2) (2 * z) z
      convert (hasDerivAt_id z).pow 2 using 1; simp [pow_one, mul_one]
    have hd : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * z) z := by
      simpa [add_comm] using hp.const_add 1
    have h := hn.div hd (by positivity)
    change HasDerivAt (fun x : ℝ => 2 * x / (1 + x ^ 2))
      (2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2) z
    convert h using 1; ring
  have hderiv_nonneg : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      0 ≤ 2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2 := by
    intro z hz
    have : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    positivity
  have hpoint : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      q z = (g ∘ φ) z * (2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2) := by
    intro z hzo
    have hphi : φ z ∈ Set.Ioo (-1 : ℝ) 1 := hphi_oo z hzo
    have harg : 1 - φ z ^ 2 = ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 := by
      change 1 - (2 * z / (1 + z ^ 2)) ^ 2 =
        ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2
      have hden : 1 + z ^ 2 ≠ 0 := by positivity
      field_simp [hden]
      ring
    have hfactor : 0 < (1 - z ^ 2) / (1 + z ^ 2) := by
      have hzsq : 0 < 1 - z ^ 2 := by nlinarith [hzo.1, hzo.2]
      positivity
    have hsqrt : Real.sqrt (1 - φ z ^ 2) = (1 - z ^ 2) / (1 + z ^ 2) := by
      rw [harg, Real.sqrt_sq_eq_abs, abs_of_pos hfactor]
    have hsqrt_inv : Real.sqrt ((1 - φ z ^ 2)⁻¹) =
        ((1 - z ^ 2) / (1 + z ^ 2))⁻¹ := by
      rw [Real.sqrt_inv, hsqrt]
    have hnum : 1 - z ^ 2 ≠ 0 := ne_of_gt (by nlinarith [hzo.1, hzo.2])
    have hden : 1 + z ^ 2 ≠ 0 := by positivity
    have hdenφ : m - r * φ z ≠ 0 := ne_of_gt (by
      have hφcc : φ z ∈ Set.Icc (-1 : ℝ) 1 := Set.mem_Icc_of_Ioo hphi
      exact hdenx (φ z) hφcc)
    change q z = (g (φ z)) * (2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2)
    dsimp only [g]
    rw [hsqrt_inv]
    dsimp [q, φ]
    field_simp [hdenφ, hnum, hden]
  have hcomp_interval : IntervalIntegrable (fun z => (g ∘ φ) z * (2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2))
      volume (-1) 1 := by
    have hqcont : ContinuousOn q (Set.Icc (-1 : ℝ) 1) := by
      have hDcont : ContinuousOn (fun z : ℝ => m * (1 + z ^ 2) - 2 * r * z)
          (Set.Icc (-1 : ℝ) 1) := by fun_prop
      have hDpos : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
          0 < m * (1 + z ^ 2) - 2 * r * z := by
        intro z hz
        have hmr0 : 0 < m - r := sub_pos.mpr hmr
        nlinarith [sq_nonneg (m * z - r)]
      change ContinuousOn (fun z : ℝ => 2 / (m * (1 + z ^ 2) - 2 * r * z))
        (Set.Icc (-1 : ℝ) 1)
      exact continuousOn_const.div hDcont (fun z hz => ne_of_gt (hDpos z hz))
    have hqint : IntegrableOn q (Set.Icc (-1 : ℝ) 1) volume :=
      hqcont.integrableOn_compact isCompact_Icc
    have hqinterval : IntervalIntegrable q volume (-1) 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hqint
    apply hqinterval.congr_uIoo
    intro z hz
    have hzo : z ∈ Set.Ioo (-1 : ℝ) 1 := by
      simpa [Set.uIoo_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hz
    exact hpoint z hzo
  have hcomp_int : IntegrableOn
      (fun z => (g ∘ φ) z * (2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2))
      (Set.uIcc (-1 : ℝ) 1) volume :=
    (intervalIntegrable_iff' (f := fun z => (g ∘ φ) z *
      (2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2)) (a := (-1 : ℝ)) (b := 1)
      (μ := volume)).mp hcomp_interval
  have hderiv_has : ∀ z ∈ Set.Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1),
      HasDerivWithinAt φ (2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2) (Set.Ioi z) z := by
    intro z hz
    have hz' : z ∈ Set.Ioo (-1 : ℝ) 1 := by simpa using hz
    exact (hderiv z).hasDerivWithinAt
  have hcont_phi : ContinuousOn φ (Set.uIcc (-1 : ℝ) 1) := by
    change ContinuousOn (fun z : ℝ => 2 * z / (1 + z ^ 2)) (Set.uIcc (-1 : ℝ) 1)
    apply (continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.add (continuousOn_id.pow 2))
    intro z hz
    have hpos : 0 < 1 + z ^ 2 := by positivity
    exact ne_of_gt hpos
  have hg_cont_image : ContinuousOn g (φ '' Set.Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1)) := by
    simpa [min_eq_left (by norm_num : (-1 : ℝ) ≤ 1),
      max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)] using
        hgcont.mono (Set.image_subset_iff.mpr hphi_oo)
  have hphi_uicc : ∀ z ∈ Set.uIcc (-1 : ℝ) 1, φ z ∈ Set.Icc (-1 : ℝ) 1 := by
    intro z hz
    have hz' : z ∈ Set.Icc (-1 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hz
    exact hphi_cc z hz'
  have hg_int_image : IntegrableOn g (φ '' Set.uIcc (-1 : ℝ) 1) volume :=
    hgcc.mono_set (Set.image_subset_iff.mpr hphi_uicc)
  have hchange := intervalIntegral.integral_comp_mul_deriv'''
    (a := (-1 : ℝ)) (b := 1) (f := φ)
    (f' := fun z => 2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2) (g := g)
    hcont_phi hderiv_has hg_cont_image hg_int_image hcomp_int
  have hphi_endpoints : φ (-1) = -1 ∧ φ 1 = 1 := by
    constructor <;> norm_num [φ]
  rw [hphi_endpoints.1, hphi_endpoints.2] at hchange
  calc
    (∫ x in (-1 : ℝ)..1, g x) = ∫ z in (-1 : ℝ)..1,
        (g ∘ φ) z * (2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2) := hchange.symm
    _ = ∫ z in (-1 : ℝ)..1, q z := by
      apply intervalIntegral.integral_congr_uIoo
      intro z hz
      have hz' : z ∈ Set.Ioo (-1 : ℝ) 1 := by
        simpa [Set.uIoo_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hz
      exact (hpoint z hz').symm

lemma integral_arcsine_kernel_eval {m r : ℝ} (hr : 0 < r) (hmr : r < m) :
    (∫ x in (-1 : ℝ)..1, (m - r * x)⁻¹ * Real.sqrt (1 - x ^ 2)⁻¹) =
      π / Real.sqrt ((m + r) * (m - r)) := by
  have hA : 0 < m + r := by linarith
  have hC : 0 < m - r := sub_pos.mpr hmr
  have hrat := integral_rational_kernel hA hC
  have hden (z : ℝ) :
      ((m + r + (m - r)) / 2) * (1 + z ^ 2) - (m + r - (m - r)) * z =
        m * (1 + z ^ 2) - 2 * r * z := by ring
  calc
    (∫ x in (-1 : ℝ)..1, (m - r * x)⁻¹ * Real.sqrt (1 - x ^ 2)⁻¹) =
        ∫ z in (-1 : ℝ)..1, 2 / (m * (1 + z ^ 2) - 2 * r * z) :=
      integral_arcsine_kernel hr hmr
    _ = ∫ z in (-1 : ℝ)..1,
        2 / (((m + r + (m - r)) / 2) * (1 + z ^ 2) - (m + r - (m - r)) * z) := by
      apply intervalIntegral.integral_congr_uIoo
      intro z hz
      change 2 / (m * (1 + z ^ 2) - 2 * r * z) =
        2 / (((m + r + (m - r)) / 2) * (1 + z ^ 2) -
          (m + r - (m - r)) * z)
      rw [← hden z]
    _ = π / Real.sqrt ((m + r) * (m - r)) := by
      exact hrat

end Krzyz.AbelPrefix
