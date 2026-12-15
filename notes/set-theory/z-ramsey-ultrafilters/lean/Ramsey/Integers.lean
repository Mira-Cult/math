module

public import Ramsey.Selectivity

/-!
# Transport between a half-line of ℤ and ℕ

An ultrafilter chooses a half-line. On that member, the absolute-value
map has a distance-preserving inverse. All results are pulled back to
the original ultrafilter.
-/

@[expose] public section

namespace Ramsey

variable {U : Ultrafilter ℤ}

/-- A coloring of unordered distinct pairs is translation invariant
exactly when it comes from a coloring of positive distances. Here we
express the equivalence for the corresponding ultrafilter properties. -/
theorem zRamsey_iff_distanceColorings (U : Ultrafilter ℤ) :
    ZRamsey U ↔ ∀ f : ℕ → Bool, ∃ A ∈ U, ∃ b : Bool,
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → f (y - x).natAbs = b := by
  constructor
  · intro hr f
    exact hr (fun x y => f (y - x).natAbs)
      (fun x y _ => congrArg f (by omega))
      (fun x y z _ => congrArg f (by omega))
  · intro hr c hsym htrans
    obtain ⟨A, hA, b, hc⟩ := hr (fun d => c 0 (d : ℤ))
    refine ⟨A, hA, b, ?_⟩
    intro x hx y hy hne
    have h : c 0 (↑(y - x).natAbs) = b := hc x hx y hy hne
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · rw [← htrans x y (-x) hne, show x + -x = 0 by omega,
        show y + -x = ↑(y - x).natAbs by omega]
      exact h
    · rw [hsym x y hne, ← htrans y x (-y) hne.symm, show y + -y = 0 by omega,
        show x + -y = ↑(y - x).natAbs by omega]
      exact h

/-- Fix the sign on a member. The two choices for g are the two
isometric embeddings sending zero to zero. -/
theorem halfLine (U : Ultrafilter ℤ) :
    ∃ A ∈ U, ∃ g : ℕ → ℤ, Set.LeftInvOn g Int.natAbs A ∧
      ∀ x y : ℕ, x < y → (g y - g x).natAbs = y - x := by
  rcases U.mem_or_compl_mem {x : ℤ | 0 ≤ x} with h | h
  · refine ⟨_, h, fun n => (n : ℤ), ?_, ?_⟩
    · intro x hx
      exact Int.natAbs_of_nonneg hx
    · intro x y hxy
      change ((y : ℤ) - (x : ℤ)).natAbs = y - x
      omega
  · refine ⟨_, h, fun n => -(n : ℤ), ?_, ?_⟩
    · intro x hx
      change ¬0 ≤ x at hx
      exact (Int.eq_neg_natAbs_of_nonpos (by omega)).symm
    · intro x y hxy
      change (-(y : ℤ) - -(x : ℤ)).natAbs = y - x
      omega

/-- Absolute values cannot collapse a nonprincipal integer ultrafilter
to a principal ultrafilter. -/
theorem Nonprincipal.natAbs (hu : Nonprincipal U) :
    Nonprincipal (U.map Int.natAbs) := by
  intro n hn
  obtain ⟨A, hA, g, hleft, _⟩ := halfLine U
  have hlarge : {n} ∈ U.map Int.natAbs := by
    rw [hn]
    exact Ultrafilter.mem_pure.mpr rfl
  have hinf := hu.infinite (Filter.inter_mem hA (Ultrafilter.mem_map.mp hlarge))
  apply hinf
  exact (Set.finite_singleton n).of_injOn (f := Int.natAbs) (fun _ hx => hx.2)
    (hleft.injOn.mono Set.inter_subset_left)

/-- The Ramsey hypothesis on ℤ gives the metric hypothesis on ℕ. -/
theorem ZRamsey.natAbs (hr : ZRamsey U) : DistanceRamsey (U.map Int.natAbs) := by
  intro f
  obtain ⟨A, hA, g, hleft, hdist⟩ := halfLine U
  obtain ⟨B, hB, b, hc⟩ := (zRamsey_iff_distanceColorings U).mp hr f
  refine ⟨g ⁻¹' B, Ultrafilter.mem_map.mpr ?_, b, ?_⟩
  · refine Filter.mem_of_superset (Filter.inter_mem hA hB) ?_
    intro x hx
    change g x.natAbs ∈ B
    rw [hleft.eq hx.1]
    exact hx.2
  · intro x hx y hy hxy
    have hd := hdist x y hxy
    have hne : g x ≠ g y := by omega
    rw [← hd]
    exact hc (g x) hx (g y) hy hne

/-- Reflecting back, the selected member belongs to U itself. -/
theorem selective_of_natAbs (hs : Selective (U.map Int.natAbs)) : Selective U := by
  intro f
  obtain ⟨A, hA, g, hleft, _⟩ := halfLine U
  obtain ⟨B, hB, hv⟩ := hs (f ∘ g)
  refine ⟨A ∩ (Int.natAbs ⁻¹' B), Filter.inter_mem hA (Ultrafilter.mem_map.mp hB), ?_⟩
  rcases hv with ⟨n, hn⟩ | hi
  · left
    refine ⟨n, ?_⟩
    intro x hx
    have h : f (g x.natAbs) = n := hn x.natAbs hx.2
    rwa [hleft.eq hx.1] at h
  · right
    intro x hx y hy hxy
    apply hleft.injOn hx.1 hy.1
    apply hi hx.2 hy.2
    change f (g x.natAbs) = f (g y.natAbs)
    rwa [hleft.eq hx.1, hleft.eq hy.1]

end Ramsey
