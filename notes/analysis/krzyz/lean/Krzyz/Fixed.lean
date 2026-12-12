module

public import Krzyz.Inverse
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Convex.PathConnected

/-!
# The equation w = ζ g(w) on the disk

For a nonvanishing holomorphic map g bounded by one we continue the
inverse of w/g(w) from zero. Simplicity follows from the Schwarz lemma
applied to iterates of a slightly expanded disk map. This avoids the
argument principle in §2.
-/

open Set Filter Metric Complex Topology
@[expose] public section
noncomputable section
namespace Krzyz.Fixed

variable {g : ℂ → ℂ} {w ζ : ℂ}

/-- At an interior fixed point the multiplier of a disk self-map
has norm at most one. The Schwarz bounds on the iterates are uniform. -/
lemma multiplier (hg : DifferentiableOn ℂ g (ball 0 1))
    (hm : MapsTo g (ball 0 1) (ball 0 1)) (hw : w ∈ ball (0 : ℂ) 1) (hf : g w = w) :
    ‖deriv g w‖ ≤ 1 := by
  rw [mem_ball, dist_zero_right] at hw
  by_contra! h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 / (1 - ‖w‖)) h
  have hb : ball w (1 - ‖w‖) ⊆ ball (0 : ℂ) 1 :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have hi : MapsTo g^[k] (ball w (1 - ‖w‖)) (closedBall (g^[k] w) 2) := by
    intro z hz
    have hz' := hm.iterate k (hb hz)
    rw [mem_ball, dist_zero_right] at hz'
    rw [mem_closedBall, Function.iterate_fixed hf, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith)
  have hh := norm_deriv_le_div_of_mapsTo_ball ((hg.iterate hm k).mono hb) hi (sub_pos.mpr hw)
  have hd := hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw))
  rw [(hd.hasDerivAt.iterate w hf k).deriv, norm_pow] at hh
  exact hk.not_ge hh

/-- The image of z ↦ ζ g(z) has room for a small linear perturbation
fixing w. A multiplier equal to one would then become larger than one. -/
lemma simple (hg : DifferentiableOn ℂ g (ball 0 1))
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1)
    (hw : w ∈ ball (0 : ℂ) 1) (hζ : ζ ∈ ball (0 : ℂ) 1) (he : w = ζ * g w) :
    ζ * deriv g w ≠ 1 := by
  rw [mem_ball, dist_zero_right] at hζ
  intro h
  let ε := (1 - ‖ζ‖) / 3
  have hp : 0 < ε := by unfold ε; linarith
  let F (z : ℂ) := ζ * g z + ε * (z - w)
  have hd (z) (hz : z ∈ ball (0 : ℂ) 1) :
      HasDerivAt F (ζ * deriv g z + ε * 1) z :=
    ((hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.const_mul _).add
      (((hasDerivAt_id' z).sub_const w).const_mul _)
  have hf : F w = w := by simp [F, ← he]
  have hm : MapsTo F (ball 0 1) (ball 0 1) := by
    intro z hz
    rw [mem_ball, dist_zero_right]
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hp.le]
    have hz' := mem_ball_zero_iff.mp hz
    have hw' := mem_ball_zero_iff.mp hw
    have hsmall : ‖ζ‖ * ‖g z‖ ≤ ‖ζ‖ := mul_le_of_le_one_right (norm_nonneg _) (hbound z hz)
    have hdiff : ‖z - w‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hdiff hp.le
    unfold ε at *
    linarith
  have hi := multiplier (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) hm hw hf
  rw [(hd w hw).deriv, h, mul_one, ← ofReal_one, ← ofReal_add, Complex.norm_of_nonneg (by positivity)] at hi
  linarith

structure Factor (g : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ g (ball 0 1)
  bounded : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1
  nz : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0

namespace Factor

variable (h : Factor g) {r : ℝ}

def quotient (hr : r < 1) : QuotientOn where
  K := closedBall 0 r
  compact := isCompact_closedBall _ _
  F := id
  D := g
  num := continuous_id.continuousOn
  den := fun z hz => (h.analytic z (closedBall_subset_ball hr hz)).continuousAt.continuousWithinAt
  coprime := fun z hz hzero => (h.nz z (closedBall_subset_ball hr hz) hzero).elim

include h

lemma smaller (hw : w ∈ ball (0 : ℂ) 1) (he : w = ζ * g w) : ‖w‖ ≤ ‖ζ‖ := by
  calc
    ‖w‖ = ‖ζ‖ * ‖g w‖ := (congrArg norm he).trans (norm_mul _ _)
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (h.bounded w hw)

lemma regular (hr : r < 1) : (h.quotient hr).Regular (ball 0 r) := by
  intro ζ hζ w hw
  have hw' : w ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr hw.1
  have he : w = ζ * g w := hw.2
  have ha := h.analytic w hw'
  have hn := h.nz w hw'
  refine ⟨ball_subset_interior_closedBall (mem_ball_zero_iff.mpr
    ((h.smaller hw' he).trans_lt (mem_ball_zero_iff.mp hζ))), analyticAt_id.div ha hn, ?_⟩
  have hsimple := simple h.analytic.differentiableOn h.bounded hw'
    (ball_subset_ball hr.le hζ) he
  change deriv (fun z => z / g z) w ≠ 0
  rw [((hasDerivAt_id' w).fun_div ha.differentiableAt.hasDerivAt hn).deriv]
  refine div_ne_zero ?_ (pow_ne_zero _ hn)
  have heq : 1 * g w - w * deriv g w = g w * (1 - ζ * deriv g w) := by
    calc
      _ = 1 * g w - (ζ * g w) * deriv g w := by nth_rw 2 [he]
      _ = _ := by ring
  rw [heq]
  exact mul_ne_zero hn (sub_ne_zero.mpr hsimple.symm)

lemma local_solution (hr : r < 1) (hr0 : 0 < r) :
    ∃ X : ℂ → ℂ, AnalyticOnNhd ℂ X (ball 0 r) ∧
      ∀ ζ ∈ ball (0 : ℂ) r, (X ζ ∈ ball (0 : ℂ) 1 ∧ X ζ = ζ * g (X ζ)) ∧
        ∀ w, w ∈ ball (0 : ℂ) 1 ∧ w = ζ * g w → w = X ζ := by
  have h0 : ∃! z, (h.quotient hr).Solves 0 z := by
    refine ⟨0, ⟨mem_closedBall_self hr0.le, ?_⟩, ?_⟩
    · change (0 : ℂ) = 0 * g 0
      rw [zero_mul]
    · intro z h0
      exact h0.2.trans (zero_mul _)
  obtain ⟨X, ha, he⟩ := (h.quotient hr).branch (h.regular hr)
    (convex_ball _ _).isPreconnected isOpen_ball ⟨0, mem_ball_self hr0, h0⟩
  refine ⟨X, ha, ?_⟩
  intro ζ hζ
  obtain ⟨hs, hu⟩ := he ζ hζ
  refine ⟨⟨closedBall_subset_ball hr hs.1, hs.2⟩, ?_⟩
  rintro w ⟨hw, hw'⟩
  exact hu w ⟨mem_closedBall_zero_iff.mpr
    ((h.smaller hw hw').trans (mem_ball_zero_iff.mp hζ).le), hw'⟩

/-- Holomorphic dependence and uniqueness across the whole disk. -/
theorem solve :
    ∃ X : ℂ → ℂ, AnalyticOnNhd ℂ X (ball 0 1) ∧
      ∀ ζ ∈ ball (0 : ℂ) 1, (X ζ ∈ ball (0 : ℂ) 1 ∧ X ζ = ζ * g (X ζ)) ∧
        ∀ w, w ∈ ball (0 : ℂ) 1 ∧ w = ζ * g w → w = X ζ := by
  have hex : ∀ ζ ∈ ball (0 : ℂ) 1, ∃ w, (w ∈ ball (0 : ℂ) 1 ∧ w = ζ * g w) ∧
      ∀ v, v ∈ ball (0 : ℂ) 1 ∧ v = ζ * g v → v = w := by
    intro ζ hζ
    obtain ⟨r, hζr, hr⟩ := exists_between (mem_ball_zero_iff.mp hζ)
    obtain ⟨X, _, he⟩ := h.local_solution hr ((norm_nonneg _).trans_lt hζr)
    exact ⟨X ζ, he ζ (mem_ball_zero_iff.mpr hζr)⟩
  choose! X hx using hex
  refine ⟨X, ?_, hx⟩
  intro ζ hζ
  obtain ⟨r, hζr, hr⟩ := exists_between (mem_ball_zero_iff.mp hζ)
  obtain ⟨Y, ha, he⟩ := h.local_solution hr ((norm_nonneg _).trans_lt hζr)
  have hz := mem_ball_zero_iff.mpr hζr
  apply (ha ζ hz).congr
  filter_upwards [isOpen_ball.mem_nhds hz] with t ht
  exact (hx t (ball_subset_ball hr.le ht)).2 _ (he t ht).1

end Factor
end Krzyz.Fixed
