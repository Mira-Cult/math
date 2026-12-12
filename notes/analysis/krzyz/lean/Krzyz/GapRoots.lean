module

public import Krzyz.Curvature
public import Krzyz.ConvexZeros
public import Krzyz.EnumRoots
public import Krzyz.GapCount

/-!
# Every gap contains a zero of the slope

Strict convexity bounds the number of *distinct* zeros. To count with
multiplicity we also use the local analytic order at each real zero.
A double zero is stationary, hence the only zero in its gap.
-/

open Set Complex
@[expose] public section
noncomputable section
namespace Krzyz.Phase

variable {n N : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {u v : ℝ}

lemma realSlope_of_root (hn : 1 ≤ n) {x : ℝ}
    (hz : lift n x ∈ (numerator a n).roots) : realSlope a n x = 0 := by
  rw [realSlope, ((mem_numerator_roots_iff a hn).mp hz).2, zero_re]

theorem Gap.card_le_two (hg : Gap a n u v) (hn : 1 ≤ n) (hN : 1 ≤ N)
    {r : Fin (2 * N) → ℂ} (hr : ∀ i, r i ∈ (numerator a n).roots)
    (hf : ∀ w, (Finset.univ.filter (fun i => r i = w)).card =
      (numerator a n).rootMultiplicity w) :
    ∀ s : Finset (Fin (2 * N)), (∀ i ∈ s, InGap n u v (r i)) → s.card ≤ 2 := by
  have hreg := hg.2.2.2
  have hc := strictConvexOn_realSlope a hn hN (convex_Ioo u v) hreg
  apply card_root_indices_le_two hr hf (InGap n u v)
  · rintro _ h ⟨x, hx, rfl⟩
    have hle := analyticOrderAt_slope_lift_le_two a hn hN (hreg x hx) (realSlope_of_root hn h)
    rw [analyticOrderAt_slope_lift a hn (hreg x hx)] at hle
    exact_mod_cast hle
  · rintro _ _ hx' hy' ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hm
    have hzx := realSlope_of_root hn hx'
    have hd : deriv (realSlope a n) x = 0 := by
      rw [← two_le_analyticOrderAt_slope_lift_iff a hn hN (hreg x hx) hzx,
        analyticOrderAt_slope_lift a hn (hreg x hx)]
      exact_mod_cast hm
    have hd' := (hasDerivAt_realSlope a (hreg x hx)).differentiableAt.hasDerivAt
    rw [hd] at hd'
    rw [strictConvex_stationary_zero hc hx hy hzx (realSlope_of_root hn hy') hd']
  · rintro _ _ _ hx' hy' hz' ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    rcases strictConvex_zeros hc hx hy hz (realSlope_of_root hn hx')
      (realSlope_of_root hn hy') (realSlope_of_root hn hz') with h|h|h <;> simp [h]

/-- The end of §1. In the rescaled coordinates, s(x) = 1 at this point.
This includes tangencies, where the two indices of the gap coincide
as complex numbers. -/
theorem Gap.exists_slope_zero (hg : Gap a n u v) (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hcircle : ∀ z, slope a n z = 0 → ‖z‖ = 1) :
    ∃ x ∈ Ioo u v, realSlope a n x = 0 := by
  obtain ⟨r, hr, hf⟩ := exists_numerator_roots a hn
  have hu (i) : ‖r i‖ = 1 := hcircle _ ((mem_numerator_roots_iff a hn).mp (hr i)).2
  obtain ⟨i, x, hx, he⟩ := hg.exists_root hn hN r hu (fun i => numerator_root_regular a (hr i))
    (fun _ _ h => h.card_le_two hn hN hr hf)
  exact ⟨x, hx, realSlope_of_root hn (he.symm ▸ hr i)⟩

end Krzyz.Phase
