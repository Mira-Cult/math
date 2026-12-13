module

public import Ramsey.Arithmetic
public import Ramsey.Basic

/-!
# From distance colorings on ℕ to fast growth

One homogeneous set has a congruent tail modulo each power of three.
For any prescribed bound, a second coloring excludes every short pair.
A third coloring can then read off the equality of two function values.
-/

@[expose] public section

namespace Ramsey

variable {U : Ultrafilter ℕ} {A : Set ℕ}

/-- A single set, with a possibly different cutoff for each modulus. -/
def CongruentTails (A : Set ℕ) : Prop :=
  ∀ k : ℕ, ∃ a : ℕ, ∀ b ∈ A, a < b → a ≡ b [MOD 3 ^ k]

/-- First coloring. An ultrafilter picks a residue class for each modulus.
The first lemma on two adjacent gaps fills in the points between occurrences. -/
theorem DistanceRamsey.congruentTails (hr : DistanceRamsey U) (hu : Nonprincipal U) :
    ∃ A ∈ U, CongruentTails A := by
  obtain ⟨A, hA, color, hc⟩ := hr ternary
  refine ⟨A, hA, ?_⟩
  intro k
  have pick : ∃ r : Fin (3 ^ k), {x : ℕ | x % (3 ^ k) = r.val} ∈ U := by
    apply (Ultrafilter.eventually_exists_iff (f := U)
      (P := fun (r : Fin (3 ^ k)) x => x % (3 ^ k) = r.val)).mp
    exact Filter.Eventually.of_forall fun x =>
      ⟨⟨x % (3 ^ k), Nat.mod_lt x (Nat.pow_pos (by decide))⟩, rfl⟩
  obtain ⟨r, hr⟩ := pick
  have hi := hu.infinite (Filter.inter_mem hA hr)
  obtain ⟨a, ha⟩ := hi.nonempty
  refine ⟨a, ?_⟩
  intro b hb hab
  obtain ⟨c, hc', hbc⟩ := hi.exists_gt b
  have hac : a ≡ c [MOD 3 ^ k] := ha.2.trans hc'.2.symm
  exact modEq_of_ternary_eq hab hbc
    ((hc a ha.1 b hb hab).trans (hc b hb c hc'.1 hbc).symm) hac

/-- The distances realized inside A by pairs with a prescribed upper bound. -/
def shortGaps (A : Set ℕ) (h : ℕ → ℕ) : Set ℕ :=
  {d | ∃ x ∈ A, ∃ y ∈ A, x < y ∧ y ≤ h x ∧ d = y - x}

/-- Distances above a finite cutoff are all divisible by the chosen power. -/
theorem CongruentTails.eventually_dvd (ht : CongruentTails A) (h : ℕ → ℕ) (k : ℕ) :
    ∃ M : ℕ, ∀ d ∈ shortGaps A h, M < d → 3 ^ k ∣ d := by
  obtain ⟨a, ha⟩ := ht k
  obtain ⟨M, hM⟩ := ((Set.finite_Iic a).image h).bddAbove
  refine ⟨M, ?_⟩
  rintro d ⟨x, hx, y, hy, hxy, hbound, rfl⟩ hd
  have hax : a < x := by
    by_contra! hxa
    have : h x ≤ M := hM ⟨x, hxa, rfl⟩
    omega
  exact (Nat.modEq_iff_dvd' hxy.le).mp
    ((ha x hx hax).symm.trans (ha y hy (hax.trans hxy)))

/-- No infinite set can have all of its positive distances in the short-gap
set. Two large distances to a common third point would divide out the
same power of three, larger than the first gap. -/
theorem CongruentTails.noClique (ht : CongruentTails A) (h : ℕ → ℕ)
    {B : Set ℕ} (hi : B.Infinite) :
    ¬ ∀ x ∈ B, ∀ y ∈ B, x < y → y - x ∈ shortGaps A h := by
  intro hcl
  obtain ⟨a, ha⟩ := hi.nonempty
  obtain ⟨b, hb, hab⟩ := hi.exists_gt a
  obtain ⟨M, hM⟩ := ht.eventually_dvd h (b - a)
  obtain ⟨c, hc, hbc⟩ := hi.exists_gt (M + b)
  have hac' := hM _ (hcl a ha c hc (by omega)) (by omega)
  have hbc' := hM _ (hcl b hb c hc (by omega)) (by omega)
  have hd := Nat.dvd_sub hac' hbc'
  rw [show c - a - (c - b) = b - a by omega] at hd
  exact (Nat.lt_pow_self (by decide : 1 < 3)).not_ge (Nat.le_of_dvd (by omega) hd)

/-- Second coloring. This works even when the proposed growth bound is
not monotone. -/
theorem DistanceRamsey.growth (hr : DistanceRamsey U) (hu : Nonprincipal U) (h : ℕ → ℕ) :
    ∃ B ∈ U, ∀ x ∈ B, ∀ y ∈ B, x < y → h x < y := by
  classical
  obtain ⟨A, hA, ht⟩ := hr.congruentTails hu
  obtain ⟨B, hB, color, hc⟩ := hr (fun d => decide (d ∈ shortGaps A h))
  have avoid : ∀ x ∈ B, ∀ y ∈ B, x < y → y - x ∉ shortGaps A h := by
    intro x hx y hy hxy hmem
    apply ht.noClique h (hu.infinite hB)
    intro u hu' v hv huv
    exact of_decide_eq_true ((hc u hu' v hv huv).trans
      ((hc x hx y hy hxy).symm.trans (decide_eq_true hmem)))
  refine ⟨A ∩ B, Filter.inter_mem hA hB, ?_⟩
  intro x hx y hy hxy
  by_contra! hle
  exact avoid x hx.2 y hy.2 hxy ⟨x, hx.1, y, hy.1, hxy, hle, rfl⟩

/-- Every positive difference is realized by at most one increasing pair. -/
def UniqueGaps (B : Set ℕ) : Prop :=
  ∀ ⦃x y u v⦄, x ∈ B → y ∈ B → u ∈ B → v ∈ B →
    x < y → u < v → y - x = v - u → x = u ∧ y = v

theorem DistanceRamsey.uniqueGaps (hr : DistanceRamsey U) (hu : Nonprincipal U) :
    ∃ B ∈ U, UniqueGaps B := by
  obtain ⟨B, hB, hg⟩ := hr.growth hu (fun x => 2 * x)
  refine ⟨B, hB, ?_⟩
  intro x y u v hx hy hu' hv hxy huv heq
  have hx' : 2 * x < y := hg x hx y hy hxy
  have hu'' : 2 * u < v := hg u hu' v hv huv
  rcases lt_trichotomy y v with h | h | h
  · have : 2 * y < v := hg y hy v hv h
    omega
  · omega
  · have : 2 * v < y := hg v hv y hy h
    omega

end Ramsey
