module

public import Krzyz.Positive
public import Krzyz.Residue

/-!
# Matching the two inverses on an open arc

The upper-side limits of the branches and their derivatives are
conjugate, provided the region selects the lower arc on this side.
This last local condition is stated for the actual phase.
-/

open Set Filter Topology Complex ComplexConjugate
@[expose] public section
noncomputable section
namespace Krzyz.Phase.OnePole
open Krzyz.Slit (upper)

variable {n N : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {j : Fin N} {u l r : ℝ}
    {K : Set ℂ} (s : OnePole a n j (u : ℂ) K) {X Z : ℂ → ℂ}

lemma reflection (w : ℂ) : s.quotient.Q (conj w) = conj (s.quotient.Q w) := by
  by_cases h : w = (u : ℂ)
  · subst w
    simp [QuotientOn.Q, quotient]
  · have h' : conj w ≠ (u : ℂ) := by
      intro he
      exact h (by simpa using congrArg (conj : ℂ → ℂ) he)
    rw [s.value h', s.value h, conj_Q]

/-- Equation (2) at a positive-height preimage of a real point.
The variable X denotes the primary branch and Z the slit branch. -/
theorem traces (hX : IsPrimary a n X) (hZ : Slit.IsInverse s.quotient Z l r)
    {t : ℝ} {z : ℂ} (hz : z ∈ upper) (ht : Q a n z = t)
    (hside : ∀ᶠ w in 𝓝 (conj z), 0 < (Q a n w).im → w ∈ K) :
    ∃ D : ℂ, 0 < D.re ∧
      Tendsto X (𝓝[upper] (t : ℂ)) (𝓝 z) ∧
      Tendsto (deriv X) (𝓝[upper] (t : ℂ)) (𝓝 D) ∧
      Tendsto Z (𝓝[upper] (t : ℂ)) (𝓝 (conj z)) ∧
      Tendsto (deriv Z) (𝓝[upper] (t : ℂ)) (𝓝 (conj D)) := by
  obtain ⟨G, ha, hg, hi, hd, he⟩ := hX.continuation s.degree hz ht
  have hval : Tendsto G (𝓝 (t : ℂ)) (𝓝 z) := by simpa only [hg] using ha.continuousAt.tendsto
  refine ⟨deriv G t, hd,
    (hval.mono_left nhdsWithin_le_nhds).congr' (he.mono fun _ h => h.eq_of_nhds),
    (ha.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (he.mono fun _ h => h.deriv_eq), ?_⟩
  have hn : z.im ≠ 0 := ne_of_gt hz
  have hn' : (conj z).im ≠ 0 := by simpa using hn
  have hu {w : ℂ} (h : w.im ≠ 0) : w ≠ (u : ℂ) := by intro he; simp [he] at h
  have hi' : s.quotient.Q ∘ G =ᶠ[𝓝 (t : ℂ)] id := by
    filter_upwards [hi, hval.eventually (s.germ (hu hn))] with y hy hy'
    exact hy'.trans hy
  have ha' : AnalyticAt ℂ s.quotient.Q (conj (G t)) := by
    rw [hg]
    exact (analytic_Q a (regular_nonreal a s.degree hn')).congr (s.germ (hu hn')).symm
  have hs : ∀ᶠ y in 𝓝 (conj (G t)),
      0 < (s.quotient.Q y).im → y ∈ s.quotient.K ∧ s.quotient.D y ≠ 0 := by
    rw [hg]
    filter_upwards [hside, eventually_ne_nhds (hu hn')] with y hy hy'
    rw [s.value hy']
    exact fun h => ⟨hy h, sub_ne_zero.mpr hy'⟩
  simpa only [hg] using Slit.conjugate_trace hZ s.reflection ha.differentiableAt hi' ha' hs

end Krzyz.Phase.OnePole
