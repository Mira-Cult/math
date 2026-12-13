module

public import Krzyz.AverageDensity
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fubini for the signed interval average

In inverse phase coordinates the density is a probability kernel
from the open interval to its exterior. The signed integral identity follows by
integrating the signed kernel against a bounded continuous test function.
No values at the two endpoints are prescribed.
-/

@[expose] public section

open Set Filter MeasureTheory

noncomputable section
namespace Krzyz.Average

variable {l r M : ℝ} {ρ F h : ℝ → ℝ}

private theorem measurable_density_pair (l r : ℝ) :
    Measurable (fun p : ℝ × ℝ => density l r p.1 p.2) := by
  have hW : Continuous (fun p : ℝ × ℝ => W l r p.1) :=
    ((continuous_fst.sub continuous_const).mul (continuous_const.sub continuous_fst)).sqrt
  have hS : Continuous (fun p : ℝ × ℝ => S l r p.2) :=
    ((continuous_snd.sub continuous_const).mul (continuous_snd.sub continuous_const)).sqrt
  have hd : Continuous (fun p : ℝ × ℝ => Real.pi * |p.1 - p.2| * S l r p.2) :=
    (continuous_const.mul (continuous_fst.sub continuous_snd).abs).mul hS
  exact hW.measurable.div hd.measurable

/-- The kernel weighted by an integrable, possibly signed interval density
is integrable on the product. Its inner integral of the norm equals the
norm of the weight almost everywhere. -/
theorem integrable_density_prod (hρ : IntegrableOn ρ (Ioo l r))
    (hm : ∀ x ∈ Ioo l r, IntegrableOn (density l r x) (outside l r) ∧
      (∫ t in outside l r, density l r x t) = 1) :
    Integrable (fun p : ℝ × ℝ => ρ p.1 * density l r p.1 p.2)
      ((volume.restrict (Ioo l r)).prod (volume.restrict (outside l r))) := by
  change Integrable ρ (volume.restrict (Ioo l r)) at hρ
  have hi : ∀ᵐ x ∂volume.restrict (Ioo l r), x ∈ Ioo l r :=
    ae_restrict_mem measurableSet_Ioo
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => ρ p.1 * density l r p.1 p.2)
      ((volume.restrict (Ioo l r)).prod (volume.restrict (outside l r))) :=
    hρ.aestronglyMeasurable.comp_fst.mul (measurable_density_pair l r).aestronglyMeasurable
  apply (integrable_prod_iff hmeas).mpr
  constructor
  · filter_upwards [hi] with x hx
    have hi' : Integrable (density l r x) (volume.restrict (outside l r)) := (hm x hx).1
    exact hi'.const_mul (ρ x)
  · apply hρ.norm.congr
    filter_upwards [hi] with x hx
    change ‖ρ x‖ = ∫ t in outside l r, ‖ρ x * density l r x t‖
    calc
      _ = ∫ t in outside l r, ‖ρ x‖ * density l r x t := by
        rw [integral_const_mul, (hm x hx).2, mul_one]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [Regularity.ae_exterior (l := l) (r := r)] with t ht
        rw [norm_mul, Real.norm_eq_abs (density l r x t), abs_of_pos (Regularity.positive hx ht)]

/-- The signed integral identity for the density, with integrability
of both sides. The test function may have either sign. -/
theorem fubini (_hlr : l < r) (hρ : IntegrableOn ρ (Ioo l r))
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
    (hm : ∀ x ∈ Ioo l r, IntegrableOn (density l r x) (outside l r) ∧
      (∫ t in outside l r, density l r x t) = 1)
    (hin : ∀ x ∈ Ioo l r, h x = ρ x)
    (hout : ∀ t ∈ outside l r,
      IntegrableOn (fun x => ρ x * density l r x t) (Ioo l r) ∧
      h t = -(∫ x in Ioo l r, ρ x * density l r x t)) :
    Integrable (fun t => F t * h t) ∧
    IntegrableOn (fun x => ρ x * (F x - H l r F x)) (Ioo l r) ∧
    (∫ t, F t * h t) = ∫ x in Ioo l r, ρ x * (F x - H l r F x) := by
  let μ : Measure ℝ := volume.restrict (Ioo l r)
  let ν : Measure ℝ := volume.restrict (outside l r)
  change Integrable ρ μ at hρ
  have hi : ∀ᵐ x ∂μ, x ∈ Ioo l r := ae_restrict_mem measurableSet_Ioo
  have hext : ∀ᵐ t ∂ν, t ∈ outside l r := Regularity.ae_exterior
  have hf (x : ℝ) : ‖F x‖ ≤ M := by rw [Real.norm_eq_abs]; exact hB _
  let K (p : ℝ × ℝ) := ρ p.1 * density l r p.1 p.2 * F p.2
  have hK : Integrable K (μ.prod ν) :=
    (integrable_density_prod hρ hm).mul_bdd (g := fun p : ℝ × ℝ => F p.2) (c := M)
      (hF.comp continuous_snd).aestronglyMeasurable (Eventually.of_forall (fun p => hf p.2))
  have e1 : (fun x => ∫ t, K (x, t) ∂ν) =ᵐ[μ] fun x => ρ x * H l r F x := by
    filter_upwards [hi] with x hx
    simp only [K, H, ite_eq_left hx, mul_assoc, integral_const_mul, ν]
  have e2 : (fun t => F t * h t) =ᵐ[ν] fun t => -(∫ x, K (x, t) ∂μ) := by
    filter_upwards [hext] with t ht
    simp only [K, μ, (hout t ht).2, mul_neg, integral_mul_const]
    rw [mul_comm]
  have hExt : IntegrableOn (fun t => F t * h t) (outside l r) :=
    hK.integral_prod_right.neg.congr e2.symm
  have e0 : (fun x => F x * h x) =ᵐ[μ] fun x => ρ x * F x := by
    filter_upwards [hi] with x hx
    rw [hin x hx, mul_comm]
  have h0 := hρ.mul_bdd (c := M) hF.aestronglyMeasurable (Eventually.of_forall hf)
  have hInt : IntegrableOn (fun x => F x * h x) (Ioo l r) := h0.congr e0.symm
  have c : (Icc l r)ᶜ = outside l r := by
    ext x
    simp only [mem_compl_iff, mem_Icc, outside, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  have heq : Ioo l r =ᵐ[volume] Icc l r := Ioo_ae_eq_Icc
  have htotal : Integrable (fun x => F x * h x) := by
    rw [← integrableOn_univ, ← union_compl_self (Icc l r), integrableOn_union, c]
    exact ⟨hInt.congr_set_ae heq.symm, hExt⟩
  have h1 := hK.integral_prod_left.congr e1
  have hR : IntegrableOn (fun x => ρ x * (F x - H l r F x)) (Ioo l r) := by
    simp only [mul_sub]
    exact h0.sub h1
  refine ⟨htotal, hR, ?_⟩
  rw [← integral_add_compl (s := Icc l r) measurableSet_Icc htotal, c,
    setIntegral_congr_set heq.symm, integral_congr_ae e0, integral_congr_ae e2,
    integral_neg, ← integral_prod_symm K hK, integral_prod K hK, integral_congr_ae e1]
  simp only [mul_sub]
  rw [integral_sub h0 h1, sub_eq_add_neg]

end Krzyz.Average
