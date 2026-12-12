module

public import Krzyz.GraphSlit
public import Krzyz.Representatives
public import Krzyz.Profile
public import Krzyz.Recover

/-!
# Matching primary branches from the positive sets of their traces

The input to the matching argument is equality of the open positivity
sets. The component intervals, including their endpoints, then agree in
the inverse-phase coordinate. Subtracting the two slit branches gives
the analytic data needed by the reflection argument.
-/

open Set Filter Topology Complex
open Krzyz.Slit (upper)

@[expose] public section

noncomputable section
namespace Krzyz.Phase

variable {N n : ℕ} {f X W : ℂ → ℂ} {a : Atoms N f}

/-- Averaging over the roots identifies the model phases on the open upper
half-plane. The computation uses only points of the open unit disk. -/
theorem model_Q_upper (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ upper) :
    Q (modelAtoms hn) n z = Q Profile.atoms 1 z := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have he : lift n z ^ n = lift 1 z := by
    rw [lift, lift, ← exp_nat_mul, Nat.cast_one, div_one]
    congr 1
    field_simp
  have havg := average_kernel hn (lift_disk hn hz)
  rw [he] at havg
  rw [Q, Q, Y, Y]
  congr 2
  rw [Fin.sum_univ_one, Profile.mass_eq, Profile.node_eq, ofReal_one, one_mul]
  simpa only [term, herglotz, modelAtoms, one_mul] using havg

/-- The inverse of the one-atom phase is the primary inverse of the
degree-n model. Its translation law follows from uniqueness after the
phase identification. -/
theorem IsPrimary.model (hW : IsPrimary Profile.atoms 1 W) (hn : 1 ≤ n) :
    IsPrimary (modelAtoms hn) n W := by
  refine ⟨hW.1, ?_⟩
  intro q hq
  obtain ⟨hw, hval, huniq, -⟩ := hW.2 q hq
  refine ⟨hw, (model_Q_upper hn hw).trans hval, ?_, ?_⟩
  · intro z hz he
    exact huniq z hz ((model_Q_upper hn hz).symm.trans he)
  · have hq' : q + (period n : ℂ) ∈ upper := by simpa [upper] using hq
    have hw' : W q + (period n : ℂ) ∈ upper := by simpa [upper] using hw
    apply ((hW.2 _ hq').2.2.1 _ hw' ?_).symm
    rw [← model_Q_upper hn hw', periodic _ hn, model_Q_upper hn hw, hval]

namespace Graph

/-- Assign the trace only outside the open upper half-plane, preserving
the analytic inverse and the period law there. -/
theorem extended_primary (g : Graph a n) (hX : IsPrimary a n X) :
    IsPrimary a n (Slit.extend X g.X₀) := by
  constructor
  · intro q hq
    apply (hX.1 q hq).congr
    filter_upwards [Slit.upper_open.mem_nhds hq] with z hz
    exact (Slit.extend_of_mem X g.X₀ hz).symm
  · intro q hq
    have hq' : q + (period n : ℂ) ∈ upper := by simpa [upper] using hq
    rw [Slit.extend_of_mem _ _ hq, Slit.extend_of_mem _ _ hq']
    exact hX.2 q hq

theorem extended_regular (g : Graph a n) (hX : IsPrimary a n X) :
    DiffContOnCl ℂ (Slit.extend X g.X₀) upper :=
  Slit.diffContOnCl_extend hX.1 (g.X₀_approach hX)

variable {M m : ℕ} {f' : ℂ → ℂ} {d : Atoms M f'} {g : Graph a n} {h : Graph d m}
  {l u r p v q x : ℝ}

private theorem image_positive (ha : Arc a n g.w l u r) (hx : x ∈ Ioo (g.χ l) (g.χ r)) :
    0 < (g.X₀ x).im := by
  rw [g.X₀_im]
  apply ha.positive
  simpa only [mem_Ioo, OrderIso.lt_symm_apply, OrderIso.symm_apply_lt] using hx

private theorem image_included
    (hsame : ∀ t, 0 < (g.X₀ t).im → 0 < (h.X₀ t).im)
    (ha : Arc a n g.w l u r) (hb : Arc d m h.w p v q)
    (hx : x ∈ Ioo (g.χ l) (g.χ r)) (hy : x ∈ Ioo (h.χ p) (h.χ q)) :
    h.χ p ≤ g.χ l ∧ g.χ r ≤ h.χ q := by
  constructor
  · by_contra! hlt
    have hp := hsame _ (image_positive ha ⟨hlt, hy.1.trans hx.2⟩)
    rw [h.X₀_im, h.χ.symm_apply_apply, hb.zeroLeft] at hp
    exact (lt_irrefl _) hp
  · by_contra! hlt
    have hp := hsame _ (image_positive ha ⟨hx.1.trans hy.2, hlt⟩)
    rw [h.X₀_im, h.χ.symm_apply_apply, hb.zeroRight] at hp
    exact (lt_irrefl _) hp

/-- The component intervals coincide. Adjacent components may share an
endpoint, and no relation between the pole positions is needed. -/
theorem image_eq_of_same
    (hsame : ∀ t, 0 < (g.X₀ t).im ↔ 0 < (h.X₀ t).im)
    (ha : Arc a n g.w l u r) (hb : Arc d m h.w p v q)
    (hx : x ∈ Ioo (g.χ l) (g.χ r)) (hy : x ∈ Ioo (h.χ p) (h.χ q)) :
    g.χ l = h.χ p ∧ g.χ r = h.χ q := by
  obtain ⟨h₁, h₂⟩ := image_included (fun t => (hsame t).mp) ha hb hx hy
  obtain ⟨h₃, h₄⟩ := image_included (fun t => (hsame t).mpr) hb ha hy hx
  exact ⟨le_antisymm h₃ h₁, le_antisymm h₂ h₄⟩

private theorem slit_at (g : Graph a n) (hx : 0 < (g.X₀ x).im) :
    ∃ l u r j, Nonempty (g.SlitData l u r j) ∧ x ∈ Ioo (g.χ l) (g.χ r) := by
  rw [g.X₀_im] at hx
  obtain ⟨l, u, r, ha, hin⟩ := g.cover hx
  obtain ⟨j, hj⟩ := not_regularAt_iff.mp ha.pole
  refine ⟨l, u, r, j, ⟨g.slitData ha hj⟩, ?_⟩
  simpa only [mem_Ioo, OrderIso.lt_symm_apply, OrderIso.symm_apply_lt] using hin

private theorem matchingAt
    (hX : IsPrimary a n X) (hW : IsPrimary d m W)
    (hX₀ : ∀ t : ℝ, X t = g.X₀ t) (hW₀ : ∀ t : ℝ, W t = h.X₀ t)
    (hsame : ∀ t, 0 < (g.X₀ t).im ↔ 0 < (h.X₀ t).im) (hx : ((X - W) x).im ≠ 0) :
    ∃ Z, HalfPlane.MatchingAt (X - W) Z x := by
  have hp : 0 < (g.X₀ x).im := by
    by_contra hnp
    have hnq := mt (hsame x).mpr hnp
    have hg : (g.X₀ x).im = 0 := le_antisymm (not_lt.mp hnp) (by rw [g.X₀_im]; exact g.nonneg _)
    have hh : (h.X₀ x).im = 0 := le_antisymm (not_lt.mp hnq) (by rw [h.X₀_im]; exact h.nonneg _)
    exact hx (by rw [Pi.sub_apply, hX₀, hW₀, sub_im, hg, hh, sub_zero])
  obtain ⟨l, u, r, j, ⟨s⟩, hs⟩ := g.slit_at hp
  obtain ⟨p, v, q, i, ⟨s'⟩, hs'⟩ := h.slit_at ((hsame x).mp hp)
  obtain ⟨hl, hr⟩ := image_eq_of_same hsame s.arc s'.arc hs hs'
  refine ⟨s.Z - s'.Z, s.diffContOnCl.sub s'.diffContOnCl, ?_, ?_, ?_,
    (s.germs hX hs).sub (s'.germs hW hs')⟩
  · obtain ⟨B, -, hB⟩ := s.bounded
    obtain ⟨C, -, hC⟩ := s'.bounded
    refine ⟨B + C, fun z hz => (abs_im_le_norm _).trans ?_⟩
    exact (norm_sub_le _ _).trans (add_le_add (hB z (le_of_lt hz)) (hC z (le_of_lt hz)))
  · intro y
    rw [Pi.sub_apply, sub_im, s.im_trace, s'.im_trace, ← hl, ← hr]
    by_cases hy : y ∈ Ioo (g.χ l) (g.χ r)
    · right
      rw [ite_eq_left hy, ite_eq_left hy, Pi.sub_apply, hX₀, hW₀, sub_im]
      ring
    · left
      rw [ite_eq_right hy, ite_eq_right hy, sub_zero]
  · refine ⟨g.χ l, ?_⟩
    rw [Pi.sub_apply, sub_im, s.im_trace, s'.im_trace, ← hl, ← hr]
    simp

/-- Matched branches for graphs whose positive sets agree. Only the
boundary imaginary parts need have the indicated common period. -/
theorem matched_of_same (g : Graph a n) (h : Graph d m)
    (hX : IsPrimary a n X) (hW : IsPrimary d m W)
    (hper : Function.Periodic (fun t => (h.X₀ t).im) (period n))
    (hsame : ∀ t, 0 < (g.X₀ t).im ↔ 0 < (h.X₀ t).im) :
    HalfPlane.Matched (Slit.extend X g.X₀ - Slit.extend W h.X₀) (period n) := by
  refine ⟨period_pos g.hn, ?_, (g.extended_regular hX).sub (h.extended_regular hW), ?_, ?_⟩
  · intro y
    simp only [Pi.sub_apply, sub_im, Slit.extend_ofReal]
    exact congrArg₂ (· - ·) (g.X₀_im_periodic y) (hper y)
  · obtain ⟨B, hB⟩ := g.displacement hX
    obtain ⟨C, hC⟩ := h.displacement hW
    refine ⟨B + C, fun z hz => (abs_im_le_norm _).trans ?_⟩
    rw [Pi.sub_apply, Slit.extend_of_mem _ _ hz, Slit.extend_of_mem _ _ hz,
      ← sub_sub_sub_cancel_right (X z) (W z) z]
    exact (norm_sub_le _ _).trans (add_le_add (hB z hz) (hC z hz))
  · exact fun _ hx => matchingAt (g.extended_primary hX) (h.extended_primary hW)
      (Slit.extend_ofReal _ _) (Slit.extend_ofReal _ _) hsame hx

/-- The analytic matching conclusion of Selected.matchArcs from the equality
of the open positivity sets. Neither the number of atoms nor a separate
pairing of slit endpoints is assumed. -/
theorem matchArcs (g : Graph a n) (h : Graph Profile.atoms 1)
    (hsame : ∀ t, 0 < (g.X₀ t).im ↔ 0 < (h.X₀ t).im) :
    ∃ X W, IsPrimary a n X ∧ IsPrimary (modelAtoms g.hn) n W ∧
      HalfPlane.Matched (X - W) (period n) := by
  obtain ⟨X, hX⟩ := primary a g.hn
  obtain ⟨W, hW⟩ := primary Profile.atoms (show 1 ≤ 1 from le_rfl)
  have hper : Function.Periodic (fun t => (h.X₀ t).im) (period n) := by
    rw [show period n = n * period 1 by simp [period, mul_comm]]
    exact h.X₀_im_periodic.nat_mul n
  exact ⟨_, _, g.extended_primary hX, (h.extended_primary hW).model g.hn,
    g.matched_of_same h hX hW hper hsame⟩

/-- The matched-interval input of §7 forces every selected mass. -/
theorem match_mass_of_same (g : Graph a n) (h : Graph Profile.atoms 1)
    (hsame : ∀ t, 0 < (g.X₀ t).im ↔ 0 < (h.X₀ t).im) :
    ∀ j, a.mass j = 1 / (n : ℝ) := by
  obtain ⟨_, _, hX, hW, hm⟩ := g.matchArcs h hsame
  exact recover_masses g.hn hX hW hm

end Graph
end Krzyz.Phase
