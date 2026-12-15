module

public import Krzyz.Reflection
public import Krzyz.Residue
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Recovering the masses after interval matching

The maximum principle leaves a real constant between the primary
branches. We keep this horizontal translation. It shifts the poles but
does not change any residue, so we need no normalization at infinity.
-/

open Set Filter Topology Complex
@[expose] public section
noncomputable section
namespace Krzyz.Phase
open Krzyz.Slit (upper upper_open)

variable {n N M : ℕ} {f g X W : ℂ → ℂ} {a : Atoms N f} {b : Atoms M g}
  {T c : ℝ}

def modelAtoms (hn : 1 ≤ n) : Atoms n (exampleFn n) where
  node := root n
  distinct := root_injective hn
  unit := norm_root hn
  mass := fun _ => 1 / (n : ℝ)
  positive := fun _ => by positivity
  repr := by
    intro z hz
    rw [average_kernel hn hz]
    rfl

private lemma upper_sub {z : ℂ} (hz : z ∈ upper) (c : ℝ) : z - c ∈ upper := by
  simpa [upper] using hz

/-- The identity theorem transfers the inverse relation to all of the
upper half-plane. The inverse image need only contain one open patch. -/
theorem translated (hn : 1 ≤ n) (ha : IsPrimary a n X) (hb : IsPrimary b n W)
    (hc : ∀ w ∈ upper, (X - W) w = (c : ℂ)) :
    EqOn (Q a n) (fun z => Q b n (z - c)) upper := by
  have hq {k : ℕ} {p : ℂ → ℂ} (d : Atoms k p) (z : ℂ) (hz : z ∈ upper) :
      AnalyticAt ℂ (Q d n) z := analytic_Q d (regular_nonreal d hn (ne_of_gt hz))
  have ht : AnalyticOnNhd ℂ (fun z => Q b n (z - c)) upper := by
    intro z hz
    have hlin : AnalyticAt ℂ (fun w => w - (c : ℂ)) z := analyticAt_id.sub analyticAt_const
    exact (hq b _ (upper_sub hz c)).comp (f := fun w => w - (c : ℂ)) hlin
  have hi : I ∈ upper := by simp [upper]
  obtain ⟨hx, he, _⟩ := ha.2 I hi
  apply (show AnalyticOnNhd ℂ (Q a n) upper from hq a).eqOn_of_preconnected_of_eventuallyEq
    ht (convex_halfSpace_im_gt 0).isPreconnected hx
  have hmem := (hq a _ hx).continuousAt.eventually
    (upper_open.eventually_mem (show Q a n (X I) ∈ upper by rwa [he]))
  filter_upwards [upper_open.mem_nhds hx, hmem] with z hz hqz
  have hu : X (Q a n z) = z := ((ha.2 _ hqz).2.2.1 z hz rfl).symm
  have heq := hc _ hqz
  rw [Pi.sub_apply, hu] at heq
  have hv : z - (c : ℂ) = W (Q a n z) := by rw [← heq, sub_sub_cancel]
  change Q a n z = Q b n (z - c)
  rw [hv, (hb.2 _ hqz).2.1]

lemma pole_exists (a : Atoms N f) (hn : 1 ≤ n) (j : Fin N) :
    ∃ u : ℝ, a.node j * lift n u = 1 := by
  have hnorm : ‖(a.node j)⁻¹‖ = 1 := by simp [a.unit j]
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).mp hnorm
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  refine ⟨n * θ, ?_⟩
  have hx : I * (↑((n : ℝ) * θ) : ℂ) / n = ↑θ * I := by
    push_cast
    field_simp
  rw [lift, hx, hθ, mul_inv_cancel₀ (norm_pos_iff.mp (by rw [a.unit]; norm_num))]

private lemma boundary_eq {F G : ℂ → ℂ} {u : ℝ} (hF : ContinuousAt F u)
    (hG : ContinuousAt G u) (he : EqOn F G upper) : F u = G u := by
  let : NeBot (𝓝[upper] (u : ℂ)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (HalfPlane.real_mem _)
  exact tendsto_nhds_unique_of_eventuallyEq (hF.tendsto.mono_left nhdsWithin_le_nhds)
    (hG.tendsto.mono_left nhdsWithin_le_nhds) (eventuallyEq_of_mem self_mem_nhdsWithin he)

private lemma off_real {z : ℂ} (hz : z ∈ upper) (u : ℝ) : z ≠ (u : ℂ) := by
  intro h
  simp [h, upper] at hz

/-- A real translation pairing the two phases pairs every mass of a
with an equal mass of b. First exclude regularity at the shifted pole
by continuity, then compare the cleared numerators. -/
theorem match_mass (hn : 1 ≤ n)
    (he : EqOn (Q a n) (fun z => Q b n (z - c)) upper)
    (j : Fin N) : ∃ k, a.mass j = b.mass k := by
  obtain ⟨u, hu⟩ := pole_exists a hn j
  have ha := (analytic_cleared a hn hu).continuousAt
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hshift : ContinuousAt (fun z : ℂ => z - c) (u : ℂ) := continuousAt_id.sub continuousAt_const
  have hsome : ∃ k, b.node k * lift n (u - (c : ℂ)) = 1 := by
    by_contra! hnone
    have hq : ContinuousAt (fun z => Q b n (z - c)) (u : ℂ) :=
      (analytic_Q b (show RegularAt b n (u - (c : ℂ)) from hnone)).continuousAt.comp
        (f := fun z => z - (c : ℂ)) hshift
    have hv : ContinuousAt (fun z : ℂ => (z - u) * Q b n (z - c)) (u : ℂ) :=
      (continuousAt_id.sub continuousAt_const).mul hq
    have hb := boundary_eq ha hv (by
      intro z hz
      simp only [cleared, off_real hz u, ↓reduceIte, he hz])
    have hm : (a.mass j : ℂ) ≠ 0 := by exact_mod_cast (a.positive j).ne'
    simp [cleared, hn0, hm] at hb
  obtain ⟨k, hk⟩ := hsome
  let v : ℂ := (u : ℂ) - c
  have hb : ContinuousAt (fun z => cleared b n k v (z - c)) (u : ℂ) :=
    (analytic_cleared b hn hk).continuousAt.comp (f := fun z => z - (c : ℂ)) hshift
  have hc := boundary_eq ha hb (by
    intro z hz
    have hne : z - (c : ℂ) ≠ v := sub_left_injective.ne (off_real hz u)
    simp only [cleared, off_real hz u, hne, ↓reduceIte, he hz]
    rw [show z - c - v = z - u from by unfold v; ring])
  have hm : 2 * (n : ℂ) * (a.mass j : ℂ) = 2 * n * (b.mass k : ℂ) := by
    simpa [cleared, v] using hc
  refine ⟨k, ?_⟩
  exact_mod_cast (mul_left_cancel₀ (mul_ne_zero two_ne_zero hn0) hm)

/-- The selected masses of §7 follow from the matched analytic data.
Matched requires the difference X - W to extend continuously to
the boundary. IsPrimary alone specifies X and W only above it. -/
theorem recover_masses (hn : 1 ≤ n)
    (ha : IsPrimary a n X) (hb : IsPrimary (modelAtoms hn) n W)
    (h : HalfPlane.Matched (X - W) T) : ∀ j, a.mass j = 1 / (n : ℝ) := by
  obtain ⟨_, hc⟩ := h.constant
  have he := translated hn ha hb hc
  intro j
  obtain ⟨k, hk⟩ := match_mass hn he j
  exact hk

end Krzyz.Phase
