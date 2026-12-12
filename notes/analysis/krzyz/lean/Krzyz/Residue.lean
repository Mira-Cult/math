module

public import Krzyz.Phase
public import Krzyz.Slit
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Clearing the pole at an atom

The numerator at the pole is fixed by the original mass. The cleared
equation is the one used by QuotientOn to continue the inverse.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Complex Bornology
namespace Krzyz.Phase

variable {n N : ℕ} {f : ℂ → ℂ} (a : Atoms N f) {u : ℂ} {j : Fin N}

def cleared (n : ℕ) (j : Fin N) (u z : ℂ) : ℂ :=
  if z = u then 2 * n * (a.mass j : ℂ) else (z - u) * Q a n z

theorem analytic_cleared (hn : 1 ≤ n) (hp : a.node j * lift n u = 1) :
    AnalyticAt ℂ (cleared a n j u) u := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  let D (z : ℂ) := 1 - a.node j * lift n z
  have hD : AnalyticAt ℂ D u := analyticAt_const.sub
    (analyticAt_const.mul (analytic_lift n u))
  have hu : D u = 0 := by simp only [D, hp, sub_self]
  let H := dslope D u
  have hH : AnalyticAt ℂ H u := by
    obtain ⟨p, h⟩ := hD
    exact h.has_fpower_series_dslope_fslope.analyticAt
  have hHu : H u = -(I / n) := by
    have hd := ((lift_deriv n u).const_mul (a.node j)).const_sub 1
    rw [show H u = deriv D u from dslope_same _ _]
    change deriv (fun z => 1 - a.node j * lift n z) u = _
    rw [hd.deriv, ← mul_assoc, hp, one_mul]
  have hH0 : H u ≠ 0 := hHu.symm ▸ neg_ne_zero.mpr (div_ne_zero I_ne_zero hn0)
  let E (z : ℂ) := (1 + a.node j * lift n z) / H z
  have hE : AnalyticAt ℂ E u :=
    (analyticAt_const.add (analyticAt_const.mul (analytic_lift n u))).div hH hH0
  have hEu : E u = 2 * I * n := by
    unfold E
    rw [hp, div_eq_iff hH0, hHu]
    field_simp
    ring_nf
    simp [I_sq]
  have hEz {z : ℂ} (h : z ≠ u) : E z = (z - u) * term n (a.node j) z := by
    unfold E H
    rw [dslope_of_ne _ h, slope_def_field, hu, sub_zero, div_div_eq_mul_div]
    unfold D term herglotz
    ring
  let R (z : ℂ) := ∑ i ∈ Finset.univ.erase j, (a.mass i : ℂ) * term n (a.node i) z
  have hR : AnalyticAt ℂ R u := by
    apply Finset.analyticAt_fun_sum
    intro i hi
    apply analyticAt_const.mul
    apply analytic_term
    intro he
    exact (Finset.mem_erase.mp hi).1
      (a.distinct (mul_right_cancel₀ (show lift n u ≠ 0 from exp_ne_zero _) (he.trans hp.symm)))
  let G (z : ℂ) := (z - u) * z - I * ((a.mass j : ℂ) * E z + (z - u) * R z)
  have hd : AnalyticAt ℂ (fun z => z - u) u := analyticAt_id.sub analyticAt_const
  have hG : AnalyticAt ℂ G u := (hd.mul analyticAt_id).sub
    (analyticAt_const.mul ((analyticAt_const.mul hE).add (hd.mul hR)))
  have he : cleared a n j u = G := by
    funext z
    by_cases hz : z = u
    · subst z
      simp only [cleared, ↓reduceIte, G, hEu, sub_self, zero_mul, add_zero]
      ring_nf
      simp [I_sq]
    · simp only [cleared, hz, ↓reduceIte, G, Q, Y, hEz hz]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      unfold R
      ring
  rwa [he]

/-- A compact region with one pole, at u. It need not have smooth boundary. -/
structure OnePole (n : ℕ) (j : Fin N) (u : ℂ) (K : Set ℂ) : Prop where
  degree : 1 ≤ n
  compact : IsCompact K
  inside : u ∈ K
  pole : a.node j * lift n u = 1
  regular : ∀ z ∈ K, z ≠ u → RegularAt a n z

namespace OnePole

variable {a} {K : Set ℂ} (s : OnePole a n j u K)

def quotient : QuotientOn where
  K := K
  compact := s.compact
  F := cleared a n j u
  D := fun z => z - u
  num := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    by_cases h : z = u
    · subst z
      exact (analytic_cleared a s.degree s.pole).continuousAt
    have hdiff : ContinuousAt (fun w : ℂ => w - u) z := continuousAt_id.sub continuousAt_const
    apply ContinuousAt.congr (hdiff.mul
      (analytic_Q a (s.regular _ hz h)).continuousAt)
    filter_upwards [eventually_ne_nhds h] with y hy
    simp [cleared, hy]
  den := (continuous_id.sub continuous_const).continuousOn
  coprime := by
    intro z _ h
    have he : z = u := sub_eq_zero.mp h
    subst z
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt s.degree
    have hm : (a.mass j : ℂ) ≠ 0 := by exact_mod_cast (a.positive j).ne'
    simp [cleared, hn, hm]

theorem value {z : ℂ} (h : z ≠ u) : s.quotient.Q z = Q a n z := by
  change cleared a n j u z / (z - u) = _
  simp [cleared, h, sub_ne_zero.mpr h]

lemma germ {z : ℂ} (h : z ≠ u) : s.quotient.Q =ᶠ[𝓝 z] Q a n := by
  filter_upwards [eventually_ne_nhds h] with y hy using s.value hy

/-- It suffices to check location and real slopes on the actual region,
once §1 has supplied its condition on the roots of A. -/
theorem regular_of_roots (T : Set ℂ)
    (hroots : ∀ w, slope a n w = 0 → ‖w‖ = 1)
    (hloc : ∀ z ∈ K, z ≠ u → Q a n z ∈ T → z ∈ interior K)
    (hreal : ∀ z ∈ K, z ≠ u → Q a n z ∈ T → z.im = 0 → deriv (Q a n) z ≠ 0) :
    s.quotient.Regular T := by
  intro q hq z hz
  have hu : z ≠ u := sub_ne_zero.mp (s.quotient.den_ne hz)
  have ht : Q a n z ∈ T := by rwa [← s.value hu, s.quotient.value hz]
  refine ⟨hloc z hz.1 hu ht, (analytic_Q a (s.regular z hz.1 hu)).congr (s.germ hu).symm, ?_⟩
  rw [(s.germ hu).deriv_eq]
  by_cases hr : z.im = 0
  · exact hreal z hz.1 hu ht hr
  exact nonreal_deriv_ne_zero a s.degree hroots hr

/-- After continuation the asymptotic coefficient of the inverse derivative
is minus the residue, with the normalization used in §3. -/
theorem limit_derivative {l r : ℝ} {X : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ X (Slit.target l r))
    (hs : ∀ q ∈ Slit.target l r, s.quotient.Solves q (X q)) :
    Tendsto (fun q => q ^ 2 * deriv X q) (cobounded ℂ) (𝓝 (-(2 * n * (a.mass j : ℂ)))) := by
  have he := Slit.Geometry.outside_compact l r
  have hv : s.quotient.F u = 2 * n * (a.mass j : ℂ) := by simp [quotient, cleared]
  rw [← hv]
  apply s.quotient.scaled_derivative s.inside (fun _ => rfl)
    (analytic_cleared a s.degree s.pole) (he.mono hs)
  filter_upwards [he] with q hq
  refine ⟨(ha _ hq).differentiableAt, ?_⟩
  filter_upwards [(Slit.isOpen _ _).mem_nhds hq] with w hw using s.quotient.value (hs _ hw)

end OnePole
end Krzyz.Phase
