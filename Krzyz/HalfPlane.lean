module

public import Krzyz.Boundary
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Complex.Convex

/-!
# A maximum principle on the primary half-plane

Phragmén–Lindelöf applied to exp(-iB) gives the weak bound in §7.
At a boundary point where Im B has an even analytic continuation, a
global maximum forces Im B to be constant on the entire real line.
-/

open Set Filter Topology Complex Asymptotics Bornology ComplexConjugate
@[expose] public section
noncomputable section
namespace Krzyz.HalfPlane
open Krzyz.Slit (upper upper_open)

variable {B : ℂ → ℂ} {m : ℝ}

private def E (z : ℂ) := exp (-I * z)

private lemma enorm (z : ℂ) : ‖E z‖ = Real.exp z.im := by
  simp [E, norm_exp]

private lemma ediff : Differentiable ℂ E := by unfold E; fun_prop

lemma real_mem (x : ℝ) : (x : ℂ) ∈ closure upper := by
  rw [upper, closure_setOfPred_lt_im]
  exact le_of_eq (ofReal_im x).symm

/-- For a continuous boundary extension it suffices to know any uniform
upper bound for the imaginary part in the open half-plane. -/
theorem weak (hb : DiffContOnCl ℂ B upper)
    (hbound : ∃ C, ∀ z ∈ upper, (B z).im ≤ C)
    (hline : ∀ x : ℝ, (B x).im ≤ m) {z : ℂ} (hz : 0 ≤ z.im) : (B z).im ≤ m := by
  obtain ⟨C, hc⟩ := hbound
  let F (w : ℂ) := E (B (I * w))
  have hn (w : ℂ) (hw : 0 < w.re) : ‖F w‖ ≤ Real.exp C := by
    unfold F
    rw [enorm, Real.exp_le_exp]
    exact hc _ (by change 0 < (I * w).im; rwa [I_mul_im])
  have hd : DiffContOnCl ℂ F {w | 0 < w.re} := by
    have hd' : DiffContOnCl ℂ (fun w => B (I * w)) {w : ℂ | 0 < w.re} :=
      hb.comp (differentiable_id.const_mul I).diffContOnCl (by
        intro w hw
        change 0 < (I * w).im
        rwa [I_mul_im])
    exact ediff.diffContOnCl.comp hd' (mapsTo_univ _ _)
  have h : ‖F (-I * z)‖ ≤ Real.exp m := by
    apply PhragmenLindelof.right_half_plane_of_bounded_on_real hd
    · refine ⟨0, by norm_num, 0, isBigO_iff.mpr ⟨Real.exp C, ?_⟩⟩
      filter_upwards [Filter.eventually_inf_principal.mpr (Eventually.of_forall
        fun (w : ℂ) (h : w ∈ {w : ℂ | 0 < w.re}) => hn w h)] with w hw
      simpa using hw
    · refine ⟨Real.exp C, eventually_map.mpr ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact hn _ (by rwa [ofReal_re])
    · intro x
      unfold F
      rw [enorm, Real.exp_le_exp, mul_comm _ I, ← mul_assoc, I_mul_I, neg_one_mul]
      simpa using hline (-x)
    · simpa using hz
  unfold F at h
  rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul, enorm, Real.exp_le_exp] at h
  exact h

/-- Local reflection of the boundary values. The function H is defined
on both sides and agrees with B only on the closed upper side. -/
def EvenExtension (B : ℂ → ℂ) (x : ℝ) : Prop :=
  ∃ H : ℂ → ℂ, AnalyticAt ℂ H x ∧ (∀ z, (H (conj z)).im = (H z).im) ∧
    ∀ᶠ z in 𝓝 (x : ℂ), 0 ≤ z.im → B z = H z

/-- At a maximum on the reflected arc, the imaginary part must agree
with the maximum even on the rest of the boundary. -/
theorem strong (hb : DiffContOnCl ℂ B upper)
    (hbound : ∃ C, ∀ z ∈ upper, (B z).im ≤ C)
    {x : ℝ} (hmax : ∀ y : ℝ, (B y).im ≤ (B x).im) (he : EvenExtension B x)
    (y : ℝ) : (B y).im = (B x).im := by
  obtain ⟨H, ha, hs, hloc⟩ := he
  have hx : B x = H x := hloc.self_of_nhds (by simp)
  have hconj : Tendsto (conj : ℂ → ℂ) (𝓝 (x : ℂ)) (𝓝 (x : ℂ)) := by
    simpa using (continuous_star.continuousAt (x := (x : ℂ))).tendsto
  have hm : IsLocalMax (norm ∘ (E ∘ H)) (x : ℂ) := by
    filter_upwards [hloc, hconj.eventually hloc] with z hz hz'
    change ‖E (H z)‖ ≤ ‖E (H x)‖
    rw [enorm, enorm, Real.exp_le_exp, ← hx]
    by_cases hi : 0 ≤ z.im
    · rw [← hz hi]
      exact weak hb hbound hmax hi
    have hi' : 0 ≤ (conj z).im := by simp; linarith
    rw [← hs z, ← hz' hi']
    exact weak hb hbound hmax hi'
  have hc := eventually_eq_of_isLocalMax_norm (ha.eventually_analyticAt.mono
    fun z hz => (ediff _).comp z hz.differentiableAt) hm
  have hl : ∀ᶠ z in 𝓝 (x : ℂ), z ∈ upper → E (B z) = E (B x) := by
    filter_upwards [hc, hloc] with z hz heq
    intro hi
    rw [heq (show 0 < z.im from hi).le, hx]
    exact hz
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.mp (real_mem x) _ hl.eventually_nhds
  have heq : E ∘ B =ᶠ[𝓝 z] (fun _ => E (B x)) := by
    filter_upwards [hz, upper_open.mem_nhds hz'] with w hw hw' using hw hw'
  have hD : DiffContOnCl ℂ (E ∘ B) upper := ediff.diffContOnCl.comp hb (mapsTo_univ _ _)
  have hall := (hD.differentiableOn.analyticOnNhd upper_open).eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_const) (convex_halfSpace_im_gt 0).isPreconnected hz' heq
  have hmap : MapsTo (E ∘ B) upper {E (B x)} := fun _ h => hall h
  have hcl := hmap.closure_of_continuousOn hD.continuousOn (real_mem y)
  rw [closure_singleton, mem_singleton_iff] at hcl
  have hn := congrArg norm hcl
  simpa only [Function.comp_apply, enorm, Real.exp_eq_exp] using hn

/-- A bounded holomorphic function with real boundary values is a real
constant. The bound is only needed on the imaginary part. -/
theorem real_constant (hb : DiffContOnCl ℂ B upper)
    (hbound : ∃ C, ∀ z ∈ upper, |(B z).im| ≤ C) (hline : ∀ y : ℝ, (B y).im = 0) :
    ∃ c : ℝ, ∀ z ∈ upper, B z = c := by
  obtain ⟨C, hc⟩ := hbound
  have him (z : ℂ) (hz : z ∈ upper) : (B z).im = 0 := by
    have hi : 0 ≤ z.im := (show 0 < z.im from hz).le
    apply le_antisymm (weak hb ⟨C, fun w hw => (le_abs_self _).trans (hc w hw)⟩
      (fun x => (hline x).le) hi)
    have hneg : ∀ w ∈ upper, ((-B) w).im ≤ C := by
      intro w hw
      simpa using (neg_le_abs _).trans (hc w hw)
    simpa using weak hb.neg ⟨C, hneg⟩ (m := 0) (fun y => by simp [hline y]) hi
  have hd : EqOn (deriv B) 0 upper := by
    intro z hz
    have hmax : IsLocalMax (norm ∘ (E ∘ B)) z := by
      filter_upwards [upper_open.mem_nhds hz] with w hw
      simp only [Function.comp_apply, enorm, him w hw, him z hz, le_refl]
    have he : (fun _ => E (B z)) =ᶠ[𝓝 z] E ∘ B := by
      symm
      apply eventually_eq_of_isLocalMax_norm _ hmax
      filter_upwards [upper_open.mem_nhds hz] with w hw using (ediff _).comp w
        (hb.differentiableOn.differentiableAt (upper_open.mem_nhds hw))
    have hdb := hb.differentiableOn.differentiableAt (upper_open.mem_nhds hz)
    have hd' := (hdb.hasDerivAt.const_mul (-I)).cexp
    have hv := (hd'.congr_of_eventuallyEq he).unique (hasDerivAt_const _ _)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left
      (exp_ne_zero _))).resolve_left (neg_ne_zero.mpr I_ne_zero)
  obtain ⟨c, h⟩ := upper_open.exists_is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected hb.differentiableOn hd
  have hi : I ∈ upper := by simp [upper]
  have hc0 : c.im = 0 := (congrArg im (h I hi)).symm.trans (him _ hi)
  exact ⟨c.re, fun w hw => (h w hw).trans (Complex.ext rfl (hc0.trans (ofReal_im c.re).symm))⟩

end Krzyz.HalfPlane
