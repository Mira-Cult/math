module

public import Krzyz.Data
public import Krzyz.Matching
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.EquivFin

/-!
# Exhausting the model intervals in one period

In the equality case the selected positive intervals are translates of
the model interval by integer multiples of 2π. Translating a selected
interval by a full period adds n to that integer. Uniqueness of the
translated graph component forces distinct residues, so equality of the
degree and the number of atoms suffices for exhaustion.
-/

open Set Real
@[expose] public section
noncomputable section
namespace Krzyz.Phase.Graph.Reps

variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {g : Graph a n} (s : g.Reps)

private theorem mem_model (i : Fin N) (k m : ℤ) (t : ℝ)
    (hl : s.L i = -Profile.R + (k : ℝ) * (2 * π))
    (hr : s.R i = Profile.R + (k : ℝ) * (2 * π)) :
    t - m • period n ∈ s.pieces i ↔
      t - ((k + n * m : ℤ) : ℝ) * (2 * π) ∈ Ioo (-Profile.R) Profile.R := by
  rw [pieces, mem_Ioo, mem_Ioo, hl, hr, zsmul_eq_mul, period]
  push_cast
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private theorem shift_of_cast {k j : ℤ} (hc : (k : ZMod n) = (j : ZMod n)) :
    ∃ m : ℤ, k + n * m = j := by
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub k j n).mp hc
  exact ⟨m, by rw [← hm, add_sub_cancel]⟩

/-- Any assignment of model shifts has distinct residues. When N = n
it gives a bijection onto the full set of residues. -/
theorem residue_bijective (he : N = n) (k : Fin N → ℤ)
    (hl : ∀ i, s.L i = -Profile.R + (k i : ℝ) * (2 * π))
    (hr : ∀ i, s.R i = Profile.R + (k i : ℝ) * (2 * π)) :
    Function.Bijective (fun i => (k i : ZMod n)) := by
  let : NeZero n := ⟨Nat.ne_of_gt g.hn⟩
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by rw [Fintype.card_fin, ZMod.card, he]⟩
  intro i j hij
  obtain ⟨m, hm⟩ := shift_of_cast (k := k i) (j := k j) (n := n) hij
  let t := (k j : ℝ) * (2 * π)
  have ht : t - (k j : ℝ) * (2 * π) ∈ Ioo (-Profile.R) Profile.R := by
    rw [show t = (k j : ℝ) * (2 * π) from rfl, sub_self]
    exact ⟨neg_lt_zero.mpr Profile.R_pos, Profile.R_pos⟩
  have hi : t - m • period n ∈ s.pieces i := by
    rw [s.mem_model i (k i) m t (hl i) (hr i), hm]
    exact ht
  have hj : t - (0 : ℤ) • period n ∈ s.pieces j := by
    rw [s.mem_model j (k j) 0 t (hl j) (hr j), mul_zero, add_zero]
    exact ht
  exact (s.translate_unique hi hj).1

/-- The inverse-phase positivity sets agree everywhere, including at the
endpoints and at all translates of the cut. -/
theorem same_of_matched (h : Graph Profile.atoms 1)
    (hheight : ∀ t, 0 < (h.X₀ t).im ↔
      ∃ k : ℤ, t - (k : ℝ) * (2 * π) ∈ Ioo (-Profile.R) Profile.R)
    (he : N = n)
    (hmatch : ∀ i, ∃ k : ℤ, s.L i = -Profile.R + (k : ℝ) * (2 * π) ∧
      s.R i = Profile.R + (k : ℝ) * (2 * π)) :
    ∀ t, 0 < (g.X₀ t).im ↔ 0 < (h.X₀ t).im := by
  choose k hl hr using hmatch
  have hsurj := (s.residue_bijective he k hl hr).2
  intro t
  rw [s.positive_iff t, hheight t]
  constructor
  · rintro ⟨i, m, hi⟩
    exact ⟨k i + n * m, (s.mem_model i (k i) m t (hl i) (hr i)).mp hi⟩
  · rintro ⟨j, hj⟩
    obtain ⟨i, hi⟩ := hsurj (j : ZMod n)
    obtain ⟨m, hm⟩ := shift_of_cast (k := k i) (j := j) (n := n) hi
    refine ⟨i, m, (s.mem_model i (k i) m t (hl i) (hr i)).mpr ?_⟩
    rw [hm]
    exact hj

end Krzyz.Phase.Graph.Reps
