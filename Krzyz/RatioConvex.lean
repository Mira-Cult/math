module

public import Krzyz.Radial
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convexity of the radial quotient

This verifies convexity in the estimate for the positive contribution
to the Abel integral. We work with any right inverse of T on [0, 1].
The expression quotient (u r) extends u r / r through the origin.
-/

open Set Filter Real
open scoped Topology
@[expose] public section
noncomputable section
namespace Krzyz.Abel

private theorem exp_eq_quotient_inv (x : ℝ) :
    exp ((1 - x) / (1 + x)) = (quotient x)⁻¹ := by
  rw [quotient, ← Real.exp_neg, ← neg_div, neg_sub]

theorem T_mul_quotient (x : ℝ) : T x * quotient x = x := by
  have hq : quotient x ≠ 0 := Real.exp_ne_zero _
  rw [T, exp_eq_quotient_inv, mul_assoc, inv_mul_cancel₀ hq, mul_one]

theorem hasDerivAt_T {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt T (exp ((1 - x) / (1 + x)) * (1 + x ^ 2) / (1 + x) ^ 2) x := by
  have h := hasDerivAt_id' x
  have hd : 1 + x ≠ 0 := by positivity
  have he := ((h.const_sub 1).fun_div (h.const_add 1) hd).exp
  apply (h.fun_mul he).congr_deriv
  field_simp
  ring

theorem continuousOn_T : ContinuousOn T (Icc 0 1) :=
  fun _ hx => (hasDerivAt_T hx.1).continuousAt.continuousWithinAt

/-- Positivity of the radial derivative gives uniqueness of the inverse radius. -/
theorem strictMonoOn_T : StrictMonoOn T (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) continuousOn_T
  intro x hx
  have hx0 := (interior_subset hx).1
  rw [(hasDerivAt_T hx0).deriv]
  positivity

theorem hasDerivAt_quotient {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt quotient (2 * quotient x / (1 + x) ^ 2) x := by
  have h := hasDerivAt_id' x
  have hd : 1 + x ≠ 0 := by positivity
  apply ((h.sub_const 1).fun_div (h.const_add 1) hd).exp.congr_deriv
  unfold quotient
  ring

theorem continuousOn_quotient : ContinuousOn quotient (Icc 0 1) :=
  fun _ hx => (hasDerivAt_quotient hx.1).continuousAt.continuousWithinAt

/-- In the parameter x, the derivative of the extended ratio with respect
to the radius is increasing. Its derivative has a factor 1 - x. -/
private theorem hasDerivAt_ratioSlope {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y => 2 * quotient y ^ 2 / (1 + y ^ 2))
      (4 * quotient x ^ 2 * (1 - x) * (x ^ 2 + x + 2) /
        ((1 + x) ^ 2 * (1 + x ^ 2) ^ 2)) x := by
  have h := hasDerivAt_quotient hx
  have ha := (h.fun_pow 2).const_mul 2
  have hb := ((hasDerivAt_id' x).fun_pow 2).const_add 1
  have hd : 1 + x ^ 2 ≠ 0 := by positivity
  apply (ha.fun_div hb hd).congr_deriv
  norm_num
  field_simp
  ring

private theorem monotoneOn_ratioSlope :
    MonotoneOn (fun x => 2 * quotient x ^ 2 / (1 + x ^ 2)) (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun x hx => (hasDerivAt_ratioSlope hx.1).continuousAt.continuousWithinAt
  · exact fun x hx =>
      (hasDerivAt_ratioSlope (interior_subset hx).1).differentiableAt.differentiableWithinAt
  intro x hx
  obtain ⟨hx0, hx1⟩ := interior_subset hx
  rw [(hasDerivAt_ratioSlope hx0).deriv]
  have : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  positivity

variable {u : ℝ → ℝ} (hu : ∀ r ∈ Icc (0 : ℝ) 1, u r ∈ Icc 0 1)
    (hT : ∀ r ∈ Icc (0 : ℝ) 1, T (u r) = r)

include hT in
/-- This identity also holds at the origin, without dividing by r. -/
theorem u_eq_mul_quotient {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    u r = r * quotient (u r) := by
  simpa only [hT r hr] using (T_mul_quotient (u r)).symm

include hu hT

theorem strictMonoOn_u : StrictMonoOn u (Icc 0 1) := by
  intro x hx y hy hxy
  apply (strictMonoOn_T.lt_iff_lt (hu x hx) (hu y hy)).mp
  rwa [hT x hx, hT y hy]

/-- Order neighborhoods give continuity also at the two endpoints. -/
theorem continuousOn_u : ContinuousOn u (Icc 0 1) := by
  intro x hx
  apply tendsto_order.mpr
  constructor
  · intro a ha
    rcases lt_or_ge a 0 with ha0 | ha0
    · exact eventually_mem_nhdsWithin.mono fun y hy => ha0.trans_le (hu y hy).1
    have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha0, ha.le.trans (hu x hx).2⟩
    have hax := strictMonoOn_T ha' (hu x hx) ha
    rw [hT x hx] at hax
    have he : ∀ᶠ y in 𝓝[Icc (0 : ℝ) 1] x, T a < y :=
      eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hax)
    filter_upwards [he, eventually_mem_nhdsWithin] with y hay hy
    apply (strictMonoOn_T.lt_iff_lt ha' (hu y hy)).mp
    rwa [hT y hy]
  · intro b hb
    rcases lt_or_ge 1 b with hb1 | hb1
    · exact eventually_mem_nhdsWithin.mono fun y hy => lt_of_le_of_lt (hu y hy).2 hb1
    have hb' : b ∈ Icc (0 : ℝ) 1 := ⟨(hu x hx).1.trans hb.le, hb1⟩
    have hxb := strictMonoOn_T (hu x hx) hb' hb
    rw [hT x hx] at hxb
    have he : ∀ᶠ y in 𝓝[Icc (0 : ℝ) 1] x, y < T b :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hxb)
    filter_upwards [he, eventually_mem_nhdsWithin] with y hyb hy
    apply (strictMonoOn_T.lt_iff_lt (hu y hy) hb').mp
    rwa [hT y hy]

theorem continuousOn_quotient_u :
    ContinuousOn (fun r => quotient (u r)) (Icc 0 1) :=
  continuousOn_quotient.comp' (continuousOn_u hu hT) (fun x hx => hu x hx)

/-- The derivative in the contour proof, written using the continuous
extension of the ratio so that its monotonicity is immediate. -/
theorem hasDerivAt_quotient_u {r : ℝ} (hr : r ∈ interior (Icc (0 : ℝ) 1)) :
    HasDerivAt (fun t => quotient (u t))
      (2 * quotient (u r) ^ 2 / (1 + u r ^ 2)) r := by
  have hn := mem_interior_iff_mem_nhds.mp hr
  have hx := (hu r (interior_subset hr)).1
  have h := hasDerivAt_T hx
  have hd : exp ((1 - u r) / (1 + u r)) * (1 + u r ^ 2) / (1 + u r) ^ 2 ≠ 0 := by
    positivity
  have hi := h.of_local_left_inverse ((continuousOn_u hu hT).continuousAt hn) hd
    ((eventually_mem_set.mpr hn).mono hT)
  apply ((hasDerivAt_quotient hx).comp r hi).congr_deriv
  rw [exp_eq_quotient_inv]
  have hq : quotient (u r) ≠ 0 := Real.exp_ne_zero _
  field_simp

theorem monotoneOn_quotient_u :
    MonotoneOn (fun r => quotient (u r)) (Icc 0 1) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (continuousOn_quotient_u hu hT)
    (f' := fun r => 2 * quotient (u r) ^ 2 / (1 + u r ^ 2))
  · exact fun _ hr => (hasDerivAt_quotient_u hu hT hr).hasDerivWithinAt
  · intro r _
    positivity

theorem convexOn_quotient_u :
    ConvexOn ℝ (Icc 0 1) (fun r => quotient (u r)) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) (continuousOn_quotient_u hu hT)
  · exact fun _ hr =>
      (hasDerivAt_quotient_u hu hT hr).differentiableAt.differentiableWithinAt
  intro x hx y hy hxy
  rw [(hasDerivAt_quotient_u hu hT hx).deriv, (hasDerivAt_quotient_u hu hT hy).deriv]
  exact monotoneOn_ratioSlope (hu x (interior_subset hx)) (hu y (interior_subset hy))
    ((strictMonoOn_u hu hT).monotoneOn (interior_subset hx) (interior_subset hy) hxy)

end Krzyz.Abel
