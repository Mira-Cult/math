module

public import Krzyz.GapRoots
public import Krzyz.Arcs
public import Krzyz.GraphOrder
public import Krzyz.GraphLimit
public import Krzyz.Lens

/-!
# The boundary graph and its positive components

The geometric conclusions use the circle condition for the chosen
configuration. The height and the sign of Im Q enter through the
vertical crossing characterization.
-/

open Set Filter Topology Complex
open Krzyz.Slit (upper)
@[expose] public section
noncomputable section
namespace Krzyz.Phase

variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f}

/-- Boundary data, including the sign on either side of the graph. -/
structure Graph (a : Atoms N f) (n : ℕ) where
  hn : 1 ≤ n
  hN : 1 ≤ N
  circle : ∀ z, slope a n z = 0 → ‖z‖ = 1
  w : ℝ → ℝ
  cont : Continuous w
  per : Function.Periodic w (period n)
  nonneg : ∀ x, 0 ≤ w x
  regular : ∀ x, RegularAt a n (graphPoint w x)
  real : ∀ x, (Q a n (graphPoint w x)).im = 0
  sign : ∀ z : ℂ, 0 < z.im → (0 < (Q a n z).im ↔ w z.re < z.im) ∧
    ((Q a n z).im < 0 ↔ z.im < w z.re)
  active : ∀ x, 0 < w x ↔ ¬RegularAt a n x ∨ 0 < realSlope a n x

namespace Graph

variable (g : Graph a n) {l u r x : ℝ}

lemma side (x y : ℝ) (hy : g.w x < y) :
    0 < (Q a n (verticalPoint x y)).im := by
  have hi : (verticalPoint x y).im = y := by simp [verticalPoint]
  exact (g.sign _ (by rw [hi]; exact (g.nonneg x).trans_lt hy)).1.mpr
    (by simpa [verticalPoint] using hy)

def χ : ℝ ≃o ℝ := chi_orderIso a n g.hn g.w g.cont g.per g.nonneg g.regular g.real g.side

theorem trace (x : ℝ) : Q a n (graphPoint g.w x) = g.χ x :=
  Complex.ext (by rw [ofReal_re]; rfl) (by rw [ofReal_im, g.real])

theorem translate (x : ℝ) : g.χ (x + period n) = g.χ x + period n :=
  chi_periodic a n g.hn g.w g.per x

lemma inactive (x : ℝ) : g.w x = 0 ↔ RegularAt a n x ∧ realSlope a n x ≤ 0 := by
  have he : g.w x = 0 ↔ ¬0 < g.w x := ⟨fun h => by simp [h], fun h => le_antisymm (not_lt.mp h) (g.nonneg x)⟩
  rw [he, g.active, not_or, not_not, not_lt]

lemma at_pole {u : ℝ} (hu : ¬RegularAt a n u) : 0 < g.w u :=
  (g.active u).mpr (Or.inl hu)

lemma gap_zero (l r : ℝ) (h : Gap a n l r) : ∃ x ∈ Ioo l r, g.w x = 0 := by
  obtain ⟨x, hx, hz⟩ := h.exists_slope_zero g.hn g.hN g.circle
  exact ⟨x, hx, (g.inactive x).mpr ⟨h.2.2.2 x hx, hz.le⟩⟩

lemma gap_convex (l r : ℝ) (h : Gap a n l r) : Convex ℝ {x ∈ Ioo l r | g.w x = 0} := by
  have he : {x ∈ Ioo l r | g.w x = 0} = {x ∈ Ioo l r | realSlope a n x ≤ 0} := by
    ext x
    simp only [mem_ofPred, g.inactive]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun hx => ⟨hx.1, h.2.2.2 x hx.1, hx.2⟩⟩
  rw [he]
  exact (strictConvexOn_realSlope a g.hn g.hN (convex_Ioo l r) h.2.2.2).convexOn.convex_le 0

theorem cover (hx : 0 < g.w x) : ∃ l u r, Arc a n g.w l u r ∧ x ∈ Ioo l r :=
  exists_arc a g.hn g.hN g.cont g.per g.nonneg (fun _ => g.at_pole) g.gap_zero g.gap_convex hx

theorem arc_at (hu : ¬RegularAt a n u) : ∃ l r, Arc a n g.w l u r :=
  exists_arc_at_pole a g.hn g.hN g.cont g.per g.nonneg (fun _ => g.at_pole)
    g.gap_zero g.gap_convex hu

theorem lensData (h : Arc a n g.w l u r) {j : Fin N} (hj : a.node j * lift n u = 1) :
    LensData a n j g.w g.χ l u r := by
  have hr (t) (ht : t ∈ Icc l r) (hne : t ≠ u) : RegularAt a n t :=
    of_not_not fun hn => hne (h.only t ht hn)
  exact ⟨g.hn, hj, h.left, h.right, g.cont, h.zeroLeft, h.zeroRight, h.positive, hr,
    fun t ht hne => ((g.active t).mp (h.positive t ht)).resolve_left
      (not_not.mpr (hr t (Ioo_subset_Icc_self ht) hne)), fun z hz => (g.sign z hz).2,
    g.χ.strictMono, g.trace, g.circle⟩

def X₀ (q : ℝ) := graphPoint g.w (g.χ.symm q)

theorem X₀_continuous : Continuous g.X₀ :=
  (continuous_graphPoint g.cont).comp g.χ.symm.continuous

theorem X₀_value (q : ℝ) : Q a n (g.X₀ q) = q := by
  rw [X₀, g.trace, g.χ.apply_symm_apply]

theorem X₀_regular (q : ℝ) : RegularAt a n (g.X₀ q) := g.regular _

theorem X₀_approach {X : ℂ → ℂ} (hX : IsPrimary a n X) (q : ℝ) :
    Tendsto X (𝓝[upper] (q : ℂ)) (𝓝 (g.X₀ q)) := by
  have h := primary_tendsto_graph a n g.hn g.w g.cont g.per g.nonneg g.regular g.real
    (fun _ hz => (g.sign _ hz).1) g.χ.injective X hX (g.χ.symm q)
  change Tendsto X (𝓝[upper] (Q a n (g.X₀ q))) (𝓝 (g.X₀ q)) at h
  rw [g.X₀_value] at h
  exact h

include g in
theorem displacement {X : ℂ → ℂ} (hX : IsPrimary a n X) :
    ∃ C : ℝ, ∀ q ∈ upper, ‖X q - q‖ ≤ C :=
  primary_displacement_bounded a n g.hn g.w g.cont g.per g.nonneg g.regular
    (fun _ hz => (g.sign _ hz).1) X hX

end Graph
end Krzyz.Phase
