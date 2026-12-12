module

public import Ramsey.Distances

/-!
# Decoding a function by a third distance coloring
-/

@[expose] public section

namespace Ramsey

/-- The distances for which a pair in B has equal function values. -/
def fiberDistances (B : Set ℕ) (f : ℕ → ℕ) : Set ℕ :=
  {d | ∃ x ∈ B, ∃ y ∈ B, x < y ∧ d = y - x ∧ f x = f y}

/-- Membership of a gap in this set tests exactly the given pair. -/
theorem UniqueGaps.gap_mem_iff {B : Set ℕ} (hb : UniqueGaps B) (f : ℕ → ℕ)
    {x y : ℕ} (hx : x ∈ B) (hy : y ∈ B) (hxy : x < y) :
    y - x ∈ fiberDistances B f ↔ f x = f y := by
  constructor
  · rintro ⟨u, hu, v, hv, huv, hd, heq⟩
    obtain ⟨rfl, rfl⟩ := hb hx hy hu hv hxy huv hd
    exact heq
  · exact fun h => ⟨x, hx, y, hy, hxy, rfl, h⟩

/-- On a set of unique gaps, the third coloring gives either one fiber or
a selector through the fibers. -/
theorem DistanceRamsey.selective_of_uniqueGaps {U : Ultrafilter ℕ}
    (hr : DistanceRamsey U) {B : Set ℕ} (hB : B ∈ U) (hg : UniqueGaps B) :
    Selective U := by
  classical
  intro f
  obtain ⟨C, hC, color, hc⟩ := hr (fun d => decide (d ∈ fiberDistances B f))
  let A := B ∩ C
  have hA : A ∈ U := Filter.inter_mem hB hC
  have test : ∀ x ∈ A, ∀ y ∈ A, x < y → (f x = f y ↔ color = true) := by
    intro x hx y hy hxy
    rw [← hg.gap_mem_iff f hx.1 hy.1 hxy, ← hc x hx.2 y hy.2 hxy]
    exact decide_eq_true_iff.symm
  refine ⟨A, hA, ?_⟩
  cases h : color with
  | false =>
    right
    intro x hx y hy heq
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact Bool.false_ne_true (h.symm.trans ((test x hx y hy hlt).mp heq)) |>.elim
    · rfl
    · exact Bool.false_ne_true (h.symm.trans ((test y hy x hx hgt).mp heq.symm)) |>.elim
  | true =>
    left
    obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hA
    refine ⟨f x, ?_⟩
    intro y hy
    rcases lt_trichotomy y x with hlt | rfl | hgt
    · exact (test y hy x hx hlt).mpr h
    · rfl
    · exact ((test x hx y hy hgt).mpr h).symm

/-- The usual metric Ramsey property on the naturals implies selectivity. -/
theorem DistanceRamsey.selective {U : Ultrafilter ℕ} (hr : DistanceRamsey U)
    (hu : Nonprincipal U) : Selective U := by
  obtain ⟨B, hB, hg⟩ := hr.uniqueGaps hu
  exact hr.selective_of_uniqueGaps hB hg

end Ramsey
