module

public import Krzyz.Graph

/-!
# The primary derivative on the boundary

The derivative has a finite limit at each regular value. We use the
totalized reciprocal at critical values, so the density assigned to
those points is zero. The derivative of the phase vanishes at either
end of every positive interval, even when two intervals touch.
-/

open Set Filter Topology Complex
open Krzyz.Slit (upper)
@[expose] public section
noncomputable section
namespace Krzyz.Phase.Graph

variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} (g : Graph a n)
    {l u r x t : ℝ}

def D (t : ℝ) := (deriv (Q a n) (g.X₀ t))⁻¹

def ρ (t : ℝ) := (g.D t).re

theorem X₀_im (t : ℝ) : (g.X₀ t).im = g.w (g.χ.symm t) := by
  simp [X₀, graphPoint]

theorem X₀_real (h : (g.X₀ t).im = 0) : g.X₀ t = (g.χ.symm t : ℂ) := by
  simp [X₀_im] at h
  simp [X₀, graphPoint, h]

theorem X₀_inj : Function.Injective g.X₀ := fun x y h =>
  ofReal_injective ((g.X₀_value x).symm.trans ((congrArg (Q a n) h).trans (g.X₀_value y)))

theorem derivative_limit {X : ℂ → ℂ} (hX : IsPrimary a n X)
    (hne : deriv (Q a n) (g.X₀ t) ≠ 0) :
    Tendsto (deriv X) (𝓝[upper] (t : ℂ)) (𝓝 (g.D t)) := by
  have ha := analytic_Q a (g.X₀_regular t)
  have hd := ha.deriv.continuousAt.tendsto.comp (g.X₀_approach hX t)
  apply (hd.inv₀ hne).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz using (hX.derivative g.hn hz).1.symm

theorem derivative_pos (hne : deriv (Q a n) (g.X₀ t) ≠ 0) :
    0 < (deriv (Q a n) (g.X₀ t)).re := by
  rcases (show 0 ≤ (g.X₀ t).im from (g.X₀_im t).symm ▸ g.nonneg _).eq_or_lt with he|hp
  · have hv := g.X₀_real he.symm
    have hc := (g.inactive _).mp ((g.X₀_im t).symm.trans he.symm)
    rw [hv, deriv_Q_eq_realSlope a g.hn hc.1] at hne ⊢
    have hn : realSlope a n (g.χ.symm t) ≠ 0 := fun hh => hne (by simp [hh])
    rw [← Complex.ofReal_natCast, div_ofReal_re, neg_re, ofReal_re]
    exact div_pos (neg_pos.mpr (lt_of_le_of_ne hc.2 hn)) (by have := g.hn; positivity)
  exact re_deriv_pos a g.hn hp (by simp [g.X₀_value])

theorem regular_above (hp : 0 < (g.X₀ t).im) : deriv (Q a n) (g.X₀ t) ≠ 0 := by
  have h := re_deriv_pos a g.hn (z := g.X₀ t) hp (by simp [g.X₀_value])
  intro he
  simp [he] at h

theorem ρ_pos (hne : deriv (Q a n) (g.X₀ t) ≠ 0) : 0 < g.ρ t := by
  rw [ρ, D, inv_re]
  exact div_pos (g.derivative_pos hne) (normSq_pos.mpr hne)

theorem ρ_nonneg (t : ℝ) : 0 ≤ g.ρ t := by
  by_cases h : deriv (Q a n) (g.X₀ t) = 0
  · simp [ρ, D, h]
  exact (g.ρ_pos h).le

theorem endpoint_slope (h : Arc a n g.w l u r) (hx : x ∈ ({l,r} : Set ℝ)) :
    realSlope a n x = 0 := by
  have hx' : g.w x = 0 ∧ x ∈ Icc l r := by
    have hlr := h.left.trans h.right
    rcases hx with rfl | hx
    · exact ⟨h.zeroLeft, le_rfl, hlr.le⟩
    obtain rfl : x = r := hx
    exact ⟨h.zeroRight, hlr.le, le_rfl⟩
  obtain ⟨hr, hs⟩ := (g.inactive _).mp hx'.1
  have : (𝓝[Ioo l r] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioo (h.left.trans h.right).ne]; exact hx'.2)
  refine le_antisymm hs (ge_of_tendsto
    ((hasDerivAt_realSlope a hr).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioo l r))) ?_)
  have he : ∀ᶠ y : ℝ in 𝓝 x, RegularAt a n y :=
    (continuous_ofReal.tendsto x).eventually hr.eventually
  filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with y hy hy'
  exact (((g.active y).mp (h.positive y hy)).resolve_left (not_not.mpr hy')).le

theorem contact (h : Arc a n g.w l u r) {j : Fin N} (hj : a.node j * lift n u = 1)
    (hx : x ∈ ({l,r} : Set ℝ)) :
    Slit.Geometry.Contact (g.lensData h hj).onePole.quotient x := by
  have hw : g.w x = 0 := by
    rcases hx with rfl | hx
    · exact h.zeroLeft
    obtain rfl : x = r := hx
    exact h.zeroRight
  have hr := ((g.inactive x).mp hw).1
  have hne : (x : ℂ) ≠ u := fun he => hr j (by rw [he]; exact hj)
  have he := (g.lensData h hj).onePole.germ hne
  refine ⟨(analytic_Q a hr).congr he.symm, ?_, Or.inr ?_⟩
  · rw [he.deriv_eq, deriv_Q_eq_realSlope a g.hn hr, g.endpoint_slope h hx]
    simp
  rw [he.iteratedDeriv_eq]
  exact iteratedDeriv_three_Q_ne_zero a g.hn g.hN hr

end Krzyz.Phase.Graph
