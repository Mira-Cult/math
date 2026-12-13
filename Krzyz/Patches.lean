module

public import Krzyz.Data
public import Krzyz.Deficit
public import Krzyz.Profile

open Set MeasureTheory Real
@[expose] public section
noncomputable section
namespace Krzyz.Phase.Graph.Reps

variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {g : Graph a n}
variable (s : g.Reps)

/-- Every one-period graph has `n` positive model patches.  We put a short
right-hand interval after each of `n` consecutive model centers in the cut
period, then discard the countable critical set of the graph density. -/
theorem patches {ψ : ℝ → ℝ}
    (hψ : ∀ t, 0 < ψ t ↔ ∃ k : ℤ, t - (k : ℝ) * (2 * π) ∈ Ioo (-Profile.R) Profile.R)
    (hc : ∀ i, ContinuousOn ((s.data ψ).K i) (s.pieces i))
    (hm : ∀ i, (∀ t ∈ s.pieces i, (s.data ψ).K i t = 0) →
      ∃ k : ℤ, s.L i = -Profile.R + (k : ℝ) * (2 * π) ∧
        s.R i = Profile.R + (k : ℝ) * (2 * π))
    (hl : (s.data ψ).Comparison) : Nonempty ((s.data ψ).ModelPatches n) := by
  classical
  let T : ℝ := 2 * Real.pi
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico
    (show 0 < T by positivity) s.c 0
  rw [zsmul_eq_mul] at hk
  have hfloorLo : (k : ℝ) * T ≤ s.c := by
    dsimp [T] at hk ⊢
    simp only [mem_Ico] at hk
    linarith [hk.1]
  have hfloorHi : s.c < (k : ℝ) * T + T := by
    dsimp [T] at hk ⊢
    simp only [mem_Ico] at hk
    linarith [hk.2]
  have hT : 0 < T := by dsimp [T]; positivity
  have hRpos : 0 < Profile.R := Profile.R_pos
  have hRltT : Profile.R < T := by dsimp [T]; linarith [Profile.R_lt_pi]
  have hRltTR : Profile.R < T - Profile.R := by
    dsimp [T]
    linarith [Profile.R_lt_pi]
  let start : ℤ := if s.c = (k : ℝ) * T then k else k + 1
  let κ : Fin n → ℤ := fun j => start + (j.1 : ℤ)
  let center : Fin n → ℝ := fun j => (κ j : ℝ) * T
  let width : Fin n → ℝ := fun j => min (Profile.R / 2)
    ((s.c + period n - center j) / 2)
  let critical : Set ℝ := {x | deriv (Q a n) (g.X₀ x) = 0}
  let patch : Fin n → Set ℝ := fun j => Ioo (center j) (center j + width j) \ critical
  have hstartLower : s.c ≤ (start : ℝ) * T := by
    dsimp [start]
    split_ifs with heq
    · rw [heq]
    · push_cast
      linarith [hfloorHi]
  have hstartUpper : (start : ℝ) * T < s.c + T := by
    dsimp [start]
    split_ifs with heq
    · rw [heq]
      linarith [hT]
    · push_cast
      have hlt : (k : ℝ) * T < s.c := lt_of_le_of_ne hfloorLo (Ne.symm heq)
      nlinarith [hT]
  have hcritical : critical.Countable := g.countable_critical
  have hcriticalZero : volume critical = 0 := hcritical.measure_zero volume
  have hcenterEq' (j : Fin n) : center j = (start : ℝ) * T + (j.1 : ℝ) * T := by
    dsimp [center, κ]
    push_cast
    ring
  have hcenterLower (j : Fin n) : s.c ≤ center j := by
    rw [hcenterEq']
    have hj : 0 ≤ (j.1 : ℝ) := Nat.cast_nonneg _
    nlinarith [hstartLower, hT]
  have hcenterUpper (j : Fin n) : center j < s.c + period n := by
    rw [hcenterEq']
    have hj : (j.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
    have hmul := mul_le_mul_of_nonneg_right hj hT.le
    change (start : ℝ) * T + (j.1 : ℝ) * T < s.c + 2 * Real.pi * (n : ℝ)
    dsimp [T] at hstartUpper hmul ⊢
    nlinarith
  have hwidthPos (j : Fin n) : 0 < width j := by
    dsimp [width]
    apply lt_min
    · positivity
    · exact div_pos (sub_pos.mpr (hcenterUpper j)) (by norm_num)
  have hwidthR (j : Fin n) : width j < Profile.R := by
    dsimp [width]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith [hRpos])
  have hwidthRoom (j : Fin n) : width j < s.c + period n - center j := by
    dsimp [width]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hcenterUpper j])
  have hwidthTR (j : Fin n) : width j < T - Profile.R :=
    (hwidthR j).trans hRltTR
  have hκ_injective : Function.Injective κ := by
    intro j₁ j₂ he
    apply Fin.ext
    dsimp [κ] at he
    omega
  have hmodelCenter (i : Fin N) (m : ℤ)
      (hL : s.L i = -Profile.R + (m : ℝ) * T)
      (hR : s.R i = Profile.R + (m : ℝ) * T)
      (j : Fin n) {x : ℝ} (hxPiece : x ∈ s.pieces i) (hxPatch : x ∈ patch j) :
      κ j = m := by
    have hp := (show x ∈ Ioo (center j) (center j + width j) ∧ x ∉ critical by
      simpa [patch] using hxPatch).1
    have hxPiece' : x ∈ Ioo (-Profile.R + (m : ℝ) * T)
        (Profile.R + (m : ℝ) * T) := by
      change x ∈ Ioo (s.L i) (s.R i) at hxPiece
      simpa [hL, hR, add_comm, add_left_comm, add_assoc] using hxPiece
    have hwidthTR' := hwidthTR j
    have hRltT' := hRltT
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hInt : κ j + 1 ≤ m := by omega
      have hReal : (κ j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hInt
      have hdist : center j + T ≤ (m : ℝ) * T := by
        calc
          center j + T = ((κ j : ℝ) + 1) * T := by dsimp [center]; ring
          _ ≤ (m : ℝ) * T := mul_le_mul_of_nonneg_right hReal hT.le
      have hupper : center j + width j < (m : ℝ) * T - Profile.R := by
        calc
          center j + width j < center j + (T - Profile.R) := by linarith
          _ = center j + T - Profile.R := by ring
          _ ≤ (m : ℝ) * T - Profile.R := by linarith
      linarith [hp.2, hxPiece'.1]
    · have hInt : m + 1 ≤ κ j := by omega
      have hReal : (m : ℝ) + 1 ≤ (κ j : ℝ) := by exact_mod_cast hInt
      have hlower : (m : ℝ) * T + Profile.R < center j := by
        calc
          (m : ℝ) * T + Profile.R < ((m : ℝ) + 1) * T := by nlinarith [hRltT]
          _ ≤ (κ j : ℝ) * T := mul_le_mul_of_nonneg_right hReal hT.le
          _ = center j := by dsimp [center]
      linarith [hp.1, hxPiece'.2]
  refine ⟨{
    patch := patch
    positive := ?_
    inside := ?_
    weight := ?_
    continuous := hc
    strict := ?_
  }⟩
  · intro j
    change 0 < volume (Ioo (center j) (center j + width j) \ critical)
    rw [measure_sdiff_null hcriticalZero]
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith [hwidthPos j])
  · intro j x hx
    change x ∈ Ioc s.c (s.c + period n)
    have hxi : x ∈ Ioo (center j) (center j + width j) :=
      (show x ∈ Ioo (center j) (center j + width j) ∧ x ∉ critical by
        simpa [patch] using hx).1
    exact ⟨(hcenterLower j).trans_lt hxi.1,
      le_of_lt (lt_trans hxi.2 (by linarith [hwidthRoom j]))⟩
  · intro j x hx
    change 0 < g.ρ x * ψ x
    have hx' : x ∈ Ioo (center j) (center j + width j) ∧ x ∉ critical := by
      simpa [patch] using hx
    have hψx : 0 < ψ x := (hψ x).2 ⟨κ j, by
      change x - center j ∈ Ioo (-Profile.R) Profile.R
      constructor
      · have hleft : 0 < x - center j := sub_pos.mpr hx'.1.1
        linarith [hRpos]
      · have hright : x - center j < width j := by linarith [hx'.1.2]
        exact hright.trans (hwidthR j)
      ⟩
    have hderiv : deriv (Q a n) (g.X₀ x) ≠ 0 := by
      intro hzero
      exact hx'.2 hzero
    exact mul_pos (g.ρ_pos hderiv) hψx
  · intro i j k hjk hij hik
    by_contra hno
    have hzero : ∀ t ∈ s.pieces i, (s.data ψ).K i t = 0 := by
      intro t ht
      have hnonneg := hl.lower i t ht
      by_contra hne
      exact hno ⟨t, ht, (hnonneg.lt_of_ne (Ne.symm hne))⟩
    obtain ⟨m, hL, hR⟩ := hm i hzero
    rcases hij with ⟨x, hxPiece, hxPatch⟩
    rcases hik with ⟨y, hyPiece, hyPatch⟩
    have hjm := hmodelCenter i m (by simpa [T] using hL) (by simpa [T] using hR)
      j hxPiece hxPatch
    have hkm := hmodelCenter i m (by simpa [T] using hL) (by simpa [T] using hR)
      k hyPiece hyPatch
    exact hjk (hκ_injective (hjm.trans hkm.symm))

end Krzyz.Phase.Graph.Reps
