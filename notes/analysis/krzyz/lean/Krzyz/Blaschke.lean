module

public import Krzyz.TraceData

open Complex Filter Topology
open scoped ComplexConjugate

@[expose] public section
noncomputable section
namespace Krzyz.Trace

def blaschke (s z : ℂ) : ℂ := (z - s) / (1 - star s * z)

def blaschkeInv (s z : ℂ) : ℂ := (1 - star s * z) / (z - s)

def blaschkeSlope (s p : ℂ) : ℂ := p * (1 - star s * s) / (1 - star s * p) ^ 2

def blaschkeInvSlope (s p : ℂ) : ℂ := -p * (1 - star s * s) / (p - s) ^ 2

def reParts {N : ℕ} (C : ℂ) (b u : Fin N → ℂ) : Direction N where
  c := C.re
  b := fun j => (b j).re
  u := fun j => (u j).re

def imParts {N : ℕ} (C : ℂ) (b u : Fin N → ℂ) : Direction N where
  c := C.im
  b := fun j => (b j).im
  u := fun j => (u j).im

lemma reParts_complex (w : ℂ) : (w.re : ℂ) + I * (w.im : ℂ) = w := by
  calc
    (w.re : ℂ) + I * (w.im : ℂ) = (w.re : ℂ) + (w.im : ℂ) * I := by ring
    _ = w := Complex.re_add_im w

lemma imParts_complex (w : ℂ) : (w.re : ℂ) - I * (w.im : ℂ) = star w := by
  calc
    (w.re : ℂ) - I * (w.im : ℂ) = star ((w.re : ℂ) + I * (w.im : ℂ)) := by
      simp [Complex.conj_I]
      ring
    _ = star w := congrArg star (reParts_complex w)

lemma field_re_im_parts {N : ℕ} (v : Fin N → ℂ) (m : Fin N → ℝ)
    (C : ℂ) (b u : Fin N → ℂ) (z : ℂ) :
    field v m (reParts C b u) z + I * field v m (imParts C b u) z =
      C + ∑ j, ((m j : ℂ) * b j * U (v j) z + I * u j * herglotz (v j) z) := by
  have hsum :
      (∑ j, ((m j : ℂ) * (b j).re * U (v j) z + I * (u j).re * herglotz (v j) z)) +
        I * ∑ j, ((m j : ℂ) * (b j).im * U (v j) z + I * (u j).im * herglotz (v j) z) =
      ∑ j, (((m j : ℂ) * (b j).re * U (v j) z + I * (u j).re * herglotz (v j) z) +
        I * ((m j : ℂ) * (b j).im * U (v j) z + I * (u j).im * herglotz (v j) z)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ = ((C.re : ℂ) + I * (C.im : ℂ)) +
        ((∑ j, ((m j : ℂ) * (b j).re * U (v j) z + I * (u j).re * herglotz (v j) z)) +
          I * ∑ j, ((m j : ℂ) * (b j).im * U (v j) z + I * (u j).im * herglotz (v j) z)) := by
      simp only [field, reParts, imParts, mul_add, Finset.mul_sum]
      abel
    _ = C + ∑ j, ((m j : ℂ) * b j * U (v j) z + I * u j * herglotz (v j) z) := by
      rw [reParts_complex, hsum]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      calc
        _ = (m j : ℂ) * ((b j).re + I * (b j).im) * U (v j) z +
            I * ((u j).re + I * (u j).im) * herglotz (v j) z := by
          ring_nf
        _ = _ := by rw [reParts_complex (b j), reParts_complex (u j)]

lemma field_re_im_parts_minus {N : ℕ} (v : Fin N → ℂ) (m : Fin N → ℝ)
    (C : ℂ) (b u : Fin N → ℂ) (z : ℂ) :
    field v m (reParts C b u) z - I * field v m (imParts C b u) z =
      star C + ∑ j, ((m j : ℂ) * star (b j) * U (v j) z +
        I * star (u j) * herglotz (v j) z) := by
  have h := field_re_im_parts v m (star C) (fun j => star (b j))
    (fun j => star (u j)) z
  have hparts :
      field v m (reParts C b u) z - I * field v m (imParts C b u) z =
        field v m (reParts (star C) (fun j => star (b j)) (fun j => star (u j))) z +
          I * field v m (imParts (star C) (fun j => star (b j)) (fun j => star (u j))) z := by
    simp [field, reParts, imParts, Complex.conj_re, Complex.conj_im,
      Finset.sum_add_distrib]
    ring
  exact hparts.trans h

lemma blaschkeSlope_conj_U {s v : ℂ} (hs : s ≠ 0) (hv : ‖v‖ = 1)
    (hden : 1 - star s * v⁻¹ ≠ 0) :
    blaschkeSlope s v⁻¹ =
      -((1 - star s * s) / (2 * star s)) * star (U v s) := by
  have hvconj : star v = v⁻¹ := (Complex.inv_eq_conj hv).symm
  have hden' : 1 - v⁻¹ * star s ≠ 0 := by simpa [mul_comm] using hden
  unfold blaschkeSlope U
  simp [hvconj]
  field_simp [hs, hden, hden']

lemma inv_of_unit_product {p v : ℂ} (hpv : p * v = 1) : p⁻¹ = v := by
  have hp0 : p ≠ 0 := by
    intro hp
    rw [hp] at hpv
    simp at hpv
  calc
    p⁻¹ = p⁻¹ * (p * v) := by rw [hpv]; simp
    _ = (p⁻¹ * p) * v := by ring
    _ = v := by simp [hp0]

lemma herglotz_inv_form {p v z : ℂ} (hpv : p * v = 1)
    (hvz : 1 - v * z ≠ 0) (hpz : p - z ≠ 0) :
    herglotz v z = (p + z) / (p - z) := by
  have hp0 : p ≠ 0 := by
    intro hp
    have : p * v = 0 := by simp [hp]
    exact absurd (hpv.symm.trans this) (by norm_num)
  have hpInv := inv_of_unit_product hpv
  have hzInv : 1 - p⁻¹ * z ≠ 0 := by simpa [hpInv] using hvz
  unfold herglotz
  rw [← hpInv]
  field_simp [hp0, hvz, hzInv, hpz]

lemma U_inv_form {p v z : ℂ} (hpv : p * v = 1)
    (_hvz : 1 - v * z ≠ 0) (hpz : p - z ≠ 0) :
    U v z = -2 * p * z / (p - z) ^ 2 := by
  have hp0 : p ≠ 0 := by
    intro hp
    have : p * v = 0 := by simp [hp]
    exact absurd (hpv.symm.trans this) (by norm_num)
  have hpInv := inv_of_unit_product hpv
  have hden : 1 - v * z = (p - z) / p := by
    field_simp [hp0]
    linear_combination -z * hpv
  have hdenInv : 1 - p⁻¹ * z = (p - z) / p := by simpa [hpInv] using hden
  unfold U
  rw [← hpInv, hdenInv]
  field_simp [hp0, hpz, _hvz]

lemma blaschke_atom_identity {s p v z : ℂ} (hp : p = v⁻¹) (hv0 : v ≠ 0)
    (hz1 : 1 - star s * z ≠ 0) (hp1 : 1 - star s * p ≠ 0)
    (hvz : 1 - v * z ≠ 0) :
    (blaschke s z - blaschke s p) * U v z - blaschkeSlope s p * herglotz v z =
      -blaschkeSlope s p * herglotz (star s) z := by
  have hz1' : 1 - z * star s ≠ 0 := by simpa [mul_comm] using hz1
  have hp1' : 1 - p * star s ≠ 0 := by simpa [mul_comm] using hp1
  have hvz' : 1 - z * v ≠ 0 := by simpa [mul_comm] using hvz
  have hpv : p * v = 1 := by rw [hp]; simp [hv0]
  have hpz : p - z ≠ 0 := by
    intro h
    apply hvz
    have hpz' : p = z := sub_eq_zero.mp h
    have this : v * p = v * z := congrArg (fun w : ℂ => v * w) hpz'
    have hvp : v * p = 1 := by simpa [mul_comm] using hpv
    rw [hvp] at this
    exact sub_eq_zero.mpr this
  rw [U_inv_form hpv hvz hpz, herglotz_inv_form hpv hvz hpz]
  unfold blaschke blaschkeSlope herglotz
  field_simp [hz1, hp1, hvz, hz1', hp1', hvz', hpz]; ring

lemma blaschkeInv_atom_identity {s p v z : ℂ} (hp : p = v⁻¹) (hv0 : v ≠ 0)
    (hs : s ≠ 0) (hzs : z - s ≠ 0) (hps : p - s ≠ 0) (hvz : 1 - v * z ≠ 0)
    (hz1 : 1 - star s * z ≠ 0) :
    (blaschkeInv s z - blaschkeInv s p) * U v z -
      blaschkeInvSlope s p * herglotz v z =
      -blaschkeInvSlope s p * herglotz s⁻¹ z := by
  have hz1' : 1 - z * star s ≠ 0 := by simpa [mul_comm] using hz1
  have hvz' : 1 - z * v ≠ 0 := by simpa [mul_comm] using hvz
  have hsz : s - z ≠ 0 := by simpa using neg_ne_zero.mpr hzs
  have hpv : p * v = 1 := by rw [hp]; simp [hv0]
  have hpz : p - z ≠ 0 := by
    intro h
    apply hvz
    have hpz' : p = z := sub_eq_zero.mp h
    have this : v * p = v * z := congrArg (fun w : ℂ => v * w) hpz'
    have hvp : v * p = 1 := by simpa [mul_comm] using hpv
    rw [hvp] at this
    exact sub_eq_zero.mpr this
  have hsInv : 1 - s⁻¹ * z ≠ 0 := by
    intro h
    apply hzs
    have hzEq : s⁻¹ * z = 1 := (sub_eq_zero.mp h).symm
    have hzEq' : z = s := by
      calc
        z = (s * s⁻¹) * z := by simp [hs]
        _ = s * (s⁻¹ * z) := by ring
        _ = s := by rw [hzEq]; simp
    exact sub_eq_zero.mpr hzEq'
  rw [U_inv_form hpv hvz hpz, herglotz_inv_form hpv hvz hpz]
  have hHs : herglotz s⁻¹ z = (s + z) / (s - z) := by
    unfold herglotz
    field_simp [hs, hsInv, hsz]
  rw [hHs]
  unfold blaschkeInv blaschkeInvSlope
  field_simp [hs, hzs, hsz, hps, hvz, hz1, hz1', hvz', hpz]; ring

lemma one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  have he : w = 1 := (sub_eq_zero.mp h).symm
  have hn : ‖w‖ = 1 := by rw [he]; simp
  linarith

theorem pair_of_A_zero {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (v : Fin N → ℂ) (m : Fin N → ℝ) (s : ℂ)
    (hv : ∀ j, ‖v j‖ = 1) (hm : ∀ j, 0 < m j)
    (hs : ‖s‖ < 1) (hA : A n v m s = 0) :
    ∃ d e, Pair n v m d e := by
  have hnpos : 0 < n := by omega
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnpos)
  have hs0 : s ≠ 0 := by
    intro hs0
    have hzero : (0 : ℂ) - (n : ℂ) = 0 := by simpa [A, U, hs0] using hA
    have hEq : (0 : ℂ) = (n : ℂ) := sub_eq_zero.mp hzero
    exact hnC hEq.symm
  have hSumU : ∑ j, (m j : ℂ) * U (v j) s = (n : ℂ) := by
    have h' : (∑ j, (m j : ℂ) * U (v j) s) - (n : ℂ) = 0 := by
      simpa [A] using hA
    exact sub_eq_zero.mp h'
  have hSumUstar : ∑ j, (m j : ℂ) * star (U (v j) s) = (n : ℂ) := by
    have h := congrArg star hSumU
    simpa using h
  let r : ℝ := ‖s‖ / 2
  have hsNormPos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hrlt : r < 1 := by dsimp [r]; linarith
  have hrltS : r < ‖s‖ := by dsimp [r]; linarith
  let c : ℂ := star s
  let D : ℂ := 1 - c * s
  let C : ℂ := (n : ℂ) * (1 + c * s) / (2 * c)
  let b : Fin N → ℂ := fun j => blaschke s ((v j)⁻¹)
  let ell : Fin N → ℂ := fun j => blaschkeSlope s ((v j)⁻¹)
  let w : Fin N → ℂ := fun j => -I * (m j : ℂ) * ell j
  let Splus : ℂ := ∑ j, (m j : ℂ) * ell j
  let bm : Fin N → ℂ := fun j => blaschkeInv s ((v j)⁻¹)
  let ellm : Fin N → ℂ := fun j => blaschkeInvSlope s ((v j)⁻¹)
  let Sminus : ℂ := ∑ j, (m j : ℂ) * ellm j
  let d : Direction N := reParts C b w
  let e : Direction N := imParts C b w
  have hc0 : c ≠ 0 := by simpa [c] using star_ne_zero.mpr hs0
  have hcNorm : ‖c‖ < 1 := by simpa [c] using hs
  have hv0 (j : Fin N) : v j ≠ 0 := norm_pos_iff.mp (by rw [hv j]; exact zero_lt_one)
  have hpUnit (j : Fin N) : ‖(v j)⁻¹‖ = 1 := by simp [hv j]
  have hdenAtom (j : Fin N) : 1 - c * (v j)⁻¹ ≠ 0 := by
    apply one_sub_ne_zero_of_norm_lt_one
    rw [norm_mul, hpUnit]
    simpa using hcNorm
  have hEll (j : Fin N) : ell j = -(D / (2 * c)) * star (U (v j) s) := by
    dsimp [ell, D, c]
    exact blaschkeSlope_conj_U hs0 (hv j) (by simpa [c] using hdenAtom j)
  have hvS (j : Fin N) : 1 - v j * s ≠ 0 := by
    apply one_sub_ne_zero_of_norm_lt_one
    rw [norm_mul, hv j, one_mul]
    exact hs
  have hPoleS (j : Fin N) : (v j)⁻¹ - s ≠ 0 := by
    intro h
    have hEq := congrArg norm (sub_eq_zero.mp h)
    rw [hpUnit j] at hEq
    linarith
  have hEllm (j : Fin N) : ellm j = (D / (2 * s)) * U (v j) s := by
    have hpv : (v j)⁻¹ * v j = 1 := by simp [hv0 j]
    have hform := U_inv_form hpv (hvS j) (by
      simpa using hPoleS j)
    dsimp [ellm, blaschkeInvSlope, D, c]
    rw [hform]
    field_simp [hs0, hPoleS j]
  have hSumPlus : Splus = -(n : ℂ) * D / (2 * c) := by
    dsimp [Splus]
    calc
      ∑ j, (m j : ℂ) * ell j =
          ∑ j, (-(D / (2 * c))) * ((m j : ℂ) * star (U (v j) s)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hEll j]
        ring
      _ = (-(D / (2 * c))) * ∑ j, (m j : ℂ) * star (U (v j) s) := by
        rw [Finset.mul_sum]
      _ = -(n : ℂ) * D / (2 * c) := by rw [hSumUstar]; ring
  have hSumMinus : Sminus = (n : ℂ) * D / (2 * s) := by
    dsimp [Sminus]
    calc
      ∑ j, (m j : ℂ) * ellm j =
          ∑ j, (D / (2 * s)) * ((m j : ℂ) * U (v j) s) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hEllm j]
        ring
      _ = (D / (2 * s)) * ∑ j, (m j : ℂ) * U (v j) s := by
        rw [Finset.mul_sum]
      _ = (n : ℂ) * D / (2 * s) := by rw [hSumU]; ring
  have hBconj (j : Fin N) : bm j = star (b j) := by
    let p : ℂ := (v j)⁻¹
    have hp0 : p ≠ 0 := inv_ne_zero (hv0 j)
    have hpv : p * v j = 1 := by dsimp [p]; simp [hv0 j]
    have hpInv := inv_of_unit_product hpv
    have hpStar : star p = v j := by
      dsimp [p]
      simp [Complex.inv_eq_conj (hv j)]
    have hnum : 1 - c * p = p * (v j - c) := by
      calc
        1 - c * p = p * v j - p * c := by rw [hpv]; ring
        _ = p * (v j - c) := by ring
    have hpsv : p * (s * v j) = s := by
      calc
        p * (s * v j) = s * (p * v j) := by ring
        _ = s := by rw [hpv]; ring
    have hden : p - s = p * (1 - s * v j) := by
      calc
        p - s = p - p * (s * v j) := by rw [hpsv]
        _ = p * (1 - s * v j) := by ring
    have hden1 : 1 - s * v j ≠ 0 := by
      apply one_sub_ne_zero_of_norm_lt_one
      rw [norm_mul, hv j]
      simpa using hs
    change (1 - c * p) / (p - s) = star ((p - s) / (1 - c * p))
    simp [c, hpStar]
    have hnum' : 1 - star s * p = p * (v j - star s) := by simpa [c] using hnum
    have hcross : (1 - star s * p) * (1 - s * v j) =
        (v j - star s) * (p - s) := by
      calc
        (1 - star s * p) * (1 - s * v j) =
            p * (v j - star s) * (1 - s * v j) := by rw [hnum']
        _ = (v j - star s) * (p * (1 - s * v j)) := by ring
        _ = (v j - star s) * (p - s) := by rw [hden]
    have hps : p - s ≠ 0 := by simpa [p] using hPoleS j
    field_simp [hden1, hps]
    simpa [mul_comm] using hcross
  have hEllm_conj (j : Fin N) : ellm j = -star (ell j) := by
    let p : ℂ := (v j)⁻¹
    have hp0 : p ≠ 0 := inv_ne_zero (hv0 j)
    have hpv : p * v j = 1 := by dsimp [p]; simp [hv0 j]
    have hpInv := inv_of_unit_product hpv
    have hpStar : star p = v j := by
      dsimp [p]
      simp [Complex.inv_eq_conj (hv j)]
    have hpsv : p * (s * v j) = s := by
      calc
        p * (s * v j) = s * (p * v j) := by ring
        _ = s := by rw [hpv]; ring
    have hden : p - s = p * (1 - s * v j) := by
      calc
        p - s = p - p * (s * v j) := by rw [hpsv]
        _ = p * (1 - s * v j) := by ring
    have hden1 : 1 - s * v j ≠ 0 := by
      apply one_sub_ne_zero_of_norm_lt_one
      rw [norm_mul, hv j]
      simpa using hs
    change -p * (1 - c * s) / (p - s) ^ 2 =
      -star (p * (1 - c * s) / (1 - c * p) ^ 2)
    simp [c, hpStar]
    rw [hden]
    field_simp [hp0, hden1, hs0]
    have hpdv : p * (1 - star s * s) * v j = 1 - star s * s := by
      calc
        p * (1 - star s * s) * v j = (1 - star s * s) * (p * v j) := by ring
        _ = 1 - star s * s := by rw [hpv]; ring
    simpa using (congrArg (fun x : ℂ => -x) hpdv).symm
  have hzden (z : ℂ) (hzr : ‖z‖ < r) : 1 - c * z ≠ 0 := by
    apply one_sub_ne_zero_of_norm_lt_one
    have hz1 : ‖z‖ < 1 := lt_trans hzr hrlt
    rw [norm_mul]
    nlinarith [norm_nonneg c, norm_nonneg z]
  have hvz (j : Fin N) (z : ℂ) (hzr : ‖z‖ < r) : 1 - v j * z ≠ 0 := by
    apply one_sub_ne_zero_of_norm_lt_one
    have hz1 : ‖z‖ < 1 := lt_trans hzr hrlt
    simpa [norm_mul, hv j] using hz1
  have hpz (j : Fin N) (z : ℂ) (hzr : ‖z‖ < r) : (v j)⁻¹ - z ≠ 0 := by
    intro h
    have he := congrArg norm (sub_eq_zero.mp h)
    rw [hpUnit j] at he
    have hz1 : ‖z‖ < 1 := lt_trans hzr hrlt
    linarith
  have hzs (z : ℂ) (hzr : ‖z‖ < r) : z - s ≠ 0 := by
    intro h
    have he := congrArg norm (sub_eq_zero.mp h)
    have hlt : ‖z‖ < ‖s‖ := lt_trans hzr hrltS
    linarith
  have hinvNorm (z : ℂ) (hzr : ‖z‖ < r) : ‖s⁻¹ * z‖ < 1 := by
    have hratio : ‖s⁻¹ * z‖ = ‖z‖ / ‖s‖ := by
      rw [norm_mul, norm_inv]
      simp [div_eq_mul_inv, mul_comm]
    rw [hratio]
    apply (div_lt_one hsNormPos).2
    exact lt_trans hzr hrltS
  have hsInvDen (z : ℂ) (hzr : ‖z‖ < r) : 1 - s⁻¹ * z ≠ 0 :=
    one_sub_ne_zero_of_norm_lt_one (hinvNorm z hzr)
  have hstarC : star C = (n : ℂ) * (1 + s * c) / (2 * s) := by
    dsimp [C, c]
    simp [map_div₀, map_mul, map_add, map_one, map_ofNat]
  have hremPlus (z : ℂ) (hzr : ‖z‖ < r) :
      C = -Splus * herglotz c z - (n : ℂ) * blaschke s z := by
    rw [hSumPlus]
    dsimp [C, D]
    unfold blaschke herglotz
    have hden : 1 - z * star s ≠ 0 := by
      simpa [c, mul_comm] using hzden z hzr
    have hden' : star s - star s * star s * z ≠ 0 := by
      have := mul_ne_zero (star_ne_zero.mpr hs0) hden
      convert this using 1
      ring
    have hdenComm : 1 - z * c ≠ 0 := by simpa [mul_comm] using hzden z hzr
    have hdenC : c - c * c * z ≠ 0 := by
      have := mul_ne_zero hc0 (hzden z hzr)
      convert this using 1
      ring
    field_simp [hc0, hden, hden', hdenComm, hzden z hzr, hdenC]
    ring
  have hremMinus (z : ℂ) (hzr : ‖z‖ < r) :
      star C = -Sminus * herglotz s⁻¹ z - (n : ℂ) * blaschkeInv s z := by
    rw [hSumMinus, hstarC]
    have hH : herglotz s⁻¹ z = (s + z) / (s - z) := by
      have h := herglotz_inv_form (p := s) (v := s⁻¹) (z := z)
        (by simp [hs0]) (by simpa [mul_comm] using hsInvDen z hzr)
        (by have h := hzs z hzr; simpa using neg_ne_zero.mpr h)
      exact h
    rw [hH]
    dsimp [D, c]
    unfold blaschkeInv
    have hden : 1 - star s * z ≠ 0 := by
      simpa [c, mul_comm] using hzden z hzr
    have hsz : s - z ≠ 0 := by
      have h := hzs z hzr
      simpa using neg_ne_zero.mpr h
    field_simp [hs0, hzs z hzr, hsz, hden]
    simp only [starRingEnd_apply]
    ring
  have hAtomPlus (j : Fin N) (z : ℂ) (hzr : ‖z‖ < r) :
      b j * U (v j) z + ell j * herglotz (v j) z =
        blaschke s z * U (v j) z + ell j * herglotz c z := by
    have hp := blaschke_atom_identity (s := s) (p := (v j)⁻¹) (v := v j) (z := z)
      rfl (hv0 j) (hzden z hzr) (hdenAtom j) (hvz j z hzr)
    dsimp [b, ell, c] at hp ⊢
    linear_combination -hp
  have hAtomMinus (j : Fin N) (z : ℂ) (hzr : ‖z‖ < r) :
      blaschkeInv s z * U (v j) z + ellm j * herglotz s⁻¹ z =
        bm j * U (v j) z + ellm j * herglotz (v j) z := by
    have hp := blaschkeInv_atom_identity (s := s) (p := (v j)⁻¹) (v := v j) (z := z)
      rfl (hv0 j) hs0 (hzs z hzr) (hPoleS j) (hvz j z hzr) (hzden z hzr)
    dsimp [bm, ellm]
    linear_combination hp
  have hsumPlusField (z : ℂ) (hzr : ‖z‖ < r) :
      ∑ j, ((m j : ℂ) * b j * U (v j) z + I * w j * herglotz (v j) z) =
        blaschke s z * (∑ j, (m j : ℂ) * U (v j) z) + Splus * herglotz c z := by
    calc
      ∑ j, ((m j : ℂ) * b j * U (v j) z + I * w j * herglotz (v j) z) =
          ∑ j, ((m j : ℂ) * (b j * U (v j) z + ell j * herglotz (v j) z)) := by
        apply Finset.sum_congr rfl
        intro j hj
        dsimp [w]
        ring_nf
        simp [Complex.I_sq]
      _ = ∑ j, ((m j : ℂ) * (blaschke s z * U (v j) z + ell j * herglotz c z)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hAtomPlus j z hzr]
      _ = (∑ j, (m j : ℂ) * (blaschke s z * U (v j) z)) +
          ∑ j, (m j : ℂ) * (ell j * herglotz c z) := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
      _ = blaschke s z * (∑ j, (m j : ℂ) * U (v j) z) + Splus * herglotz c z := by
        congr 1
        · calc
            (∑ j, (m j : ℂ) * (blaschke s z * U (v j) z)) =
                ∑ j, blaschke s z * ((m j : ℂ) * U (v j) z) := by
                  apply Finset.sum_congr rfl
                  intro j hj
                  ring
            _ = blaschke s z * ∑ j, (m j : ℂ) * U (v j) z := by rw [← Finset.mul_sum]
        · calc
            (∑ j, (m j : ℂ) * (ell j * herglotz c z)) =
                (∑ j, (m j : ℂ) * ell j) * herglotz c z := by
                  calc
                    _ = ∑ j, ((m j : ℂ) * ell j) * herglotz c z := by
                      apply Finset.sum_congr rfl
                      intro j hj
                      ring
                    _ = _ := by rw [← Finset.sum_mul]
            _ = Splus * herglotz c z := by rfl
  have hsumMinusField (z : ℂ) (hzr : ‖z‖ < r) :
      ∑ j, ((m j : ℂ) * star (b j) * U (v j) z + I * star (w j) * herglotz (v j) z) =
        blaschkeInv s z * (∑ j, (m j : ℂ) * U (v j) z) +
          Sminus * herglotz s⁻¹ z := by
    calc
      ∑ j, ((m j : ℂ) * star (b j) * U (v j) z + I * star (w j) * herglotz (v j) z) =
          ∑ j, ((m j : ℂ) * (bm j * U (v j) z + ellm j * herglotz (v j) z)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hBconj j, hEllm_conj j]
        have hstarw : star (w j) = I * (m j : ℂ) * star (ell j) := by
          dsimp [w]
          simp [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
        have hIprod : I * (I * (m j : ℂ) * star (ell j)) =
            -((m j : ℂ) * star (ell j)) := by
          calc
            I * (I * (m j : ℂ) * star (ell j)) =
                (I * I) * ((m j : ℂ) * star (ell j)) := by ring
            _ = (-1) * ((m j : ℂ) * star (ell j)) := by
              rw [← pow_two, Complex.I_sq]
            _ = _ := by ring
        rw [hstarw, hIprod]
        ring
      _ = ∑ j, ((m j : ℂ) * (blaschkeInv s z * U (v j) z + ellm j * herglotz s⁻¹ z)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [← hAtomMinus j z hzr]
      _ = (∑ j, (m j : ℂ) * (blaschkeInv s z * U (v j) z)) +
          ∑ j, (m j : ℂ) * (ellm j * herglotz s⁻¹ z) := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
      _ = blaschkeInv s z * (∑ j, (m j : ℂ) * U (v j) z) +
          Sminus * herglotz s⁻¹ z := by
        congr 1
        · calc
            (∑ j, (m j : ℂ) * (blaschkeInv s z * U (v j) z)) =
                ∑ j, blaschkeInv s z * ((m j : ℂ) * U (v j) z) := by
                  apply Finset.sum_congr rfl
                  intro j hj
                  ring
            _ = blaschkeInv s z * ∑ j, (m j : ℂ) * U (v j) z := by rw [← Finset.mul_sum]
        · calc
            (∑ j, (m j : ℂ) * (ellm j * herglotz s⁻¹ z)) =
                (∑ j, (m j : ℂ) * ellm j) * herglotz s⁻¹ z := by
                  calc
                    _ = ∑ j, ((m j : ℂ) * ellm j) * herglotz s⁻¹ z := by
                      apply Finset.sum_congr rfl
                      intro j hj
                      ring
                    _ = _ := by rw [← Finset.sum_mul]
            _ = Sminus * herglotz s⁻¹ z := by rfl
  have hfieldPlus (z : ℂ) (hzr : ‖z‖ < r) :
      field v m d z + I * field v m e z = A n v m z * blaschke s z := by
    change field v m (reParts C b w) z + I * field v m (imParts C b w) z = _
    rw [field_re_im_parts, hsumPlusField z hzr, hremPlus z hzr]
    unfold A
    ring
  have hfieldMinus (z : ℂ) (hzr : ‖z‖ < r) :
      field v m d z - I * field v m e z = A n v m z * blaschkeInv s z := by
    change field v m (reParts C b w) z - I * field v m (imParts C b w) z = _
    rw [field_re_im_parts_minus, hsumMinusField z hzr, hremMinus z hzr]
    unfold A
    ring
  let q : Fin N → ℝ := fun j =>
    (1 - ‖s‖ ^ 2) / Complex.normSq ((v j)⁻¹ - s)
  have hDreal : D = ((1 - ‖s‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [D, c]
    change 1 - star s * s = _
    have hss : star s * s = (Complex.normSq s : ℂ) := by
      have h := Complex.mul_conj (star s)
      simpa using h
    rw [hss, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hqpos (j : Fin N) : 0 < q j := by
    dsimp [q]
    apply div_pos
    · nlinarith [norm_nonneg s, hs]
    · exact Complex.normSq_pos.mpr (hPoleS j)
  have hBnorm (j : Fin N) : ‖b j‖ = 1 := by
    let p : ℂ := (v j)⁻¹
    have hp0 : p ≠ 0 := inv_ne_zero (hv0 j)
    have hpv : p * v j = 1 := by dsimp [p]; simp [hv0 j]
    have hpStar : star p = v j := by
      dsimp [p]
      simp [Complex.inv_eq_conj (hv j)]
    have hnum : 1 - c * p = p * star (p - s) := by
      calc
        1 - c * p = p * v j - p * c := by rw [hpv]; ring
        _ = p * (v j - c) := by ring
        _ = p * star (p - s) := by simp [hpStar, c]
    have hdenNorm : ‖1 - c * p‖ = ‖p - s‖ := by
      calc
        ‖1 - c * p‖ = ‖p‖ * ‖star (p - s)‖ := by rw [hnum, norm_mul]
        _ = ‖p - s‖ := by rw [norm_star, hpUnit j]; norm_num
    have hnorm : ‖blaschke s p‖ = 1 := by
      unfold blaschke
      rw [norm_div, hdenNorm]
      exact div_self (ne_of_gt (norm_pos_iff.mpr (hPoleS j)))
    simpa [b, p] using hnorm
  have hEllQ (j : Fin N) : ell j = (q j : ℂ) * b j := by
    let p : ℂ := (v j)⁻¹
    have hp0 : p ≠ 0 := inv_ne_zero (hv0 j)
    have hpv : p * v j = 1 := by dsimp [p]; simp [hv0 j]
    have hpStar : star p = v j := by
      dsimp [p]
      simp [Complex.inv_eq_conj (hv j)]
    have hden : 1 - c * p = p * star (p - s) := by
      calc
        1 - c * p = p * v j - p * c := by rw [hpv]; ring
        _ = p * (v j - c) := by ring
        _ = p * star (p - s) := by simp [hpStar, c]
    have hsq : (p - s) * star (p - s) = (Complex.normSq (p - s) : ℂ) :=
      Complex.mul_conj (p - s)
    have hqnorm : (q j : ℂ) * (Complex.normSq (p - s) : ℂ) = D := by
      dsimp [q, p]
      rw [hDreal]
      push_cast
      have hnzR : Complex.normSq ((v j)⁻¹ - s) ≠ 0 :=
        (Complex.normSq_pos.mpr (hPoleS j)).ne'
      have hnzC : (Complex.normSq ((v j)⁻¹ - s) : ℂ) ≠ 0 := by
        exact_mod_cast hnzR
      field_simp [hnzR, hnzC]
    have hden0 : 1 - c * p ≠ 0 := by simpa [p] using hdenAtom j
    have hdenfac : p * star (p - s) ≠ 0 := by rw [← hden]; exact hden0
    have hDidentity : 1 - star s * s = D := rfl
    have hstarD : star (p - s) ≠ 0 := star_ne_zero.mpr (hPoleS j)
    change blaschkeSlope s p = (q j : ℂ) * blaschke s p
    unfold blaschkeSlope blaschke
    rw [hDidentity]
    rw [hden]
    field_simp [hp0, hdenfac, hstarD]
    calc
      D = (q j : ℂ) * (Complex.normSq (p - s) : ℂ) := hqnorm.symm
      _ = (q j : ℂ) * ((p - s) * star (p - s)) := by rw [← hsq]
      _ = (p - s) * star (p - s) * (q j : ℂ) := by ring
  have hW (j : Fin N) : w j = -I * ((m j * q j : ℝ) : ℂ) * b j := by
    dsimp [w]
    rw [hEllQ j]
    push_cast
    ring
  have hunit (j : Fin N) : d.b j ^ 2 + e.b j ^ 2 = 1 := by
    change (b j).re ^ 2 + (b j).im ^ 2 = 1
    have hsq : Complex.normSq (b j) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hBnorm j]
      norm_num
    rw [Complex.normSq_apply] at hsq
    nlinarith [hsq]
  have htangent (j : Fin N) : d.b j * d.u j + e.b j * e.u j = 0 := by
    change (b j).re * (w j).re + (b j).im * (w j).im = 0
    rw [hW j]
    simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have hWnorm (j : Fin N) : ‖w j‖ = m j * q j := by
    have hpos : 0 < m j * q j := mul_pos (hm j) (hqpos j)
    calc
      ‖w j‖ = ‖-I‖ * ‖((m j * q j : ℝ) : ℂ)‖ * ‖b j‖ := by
        rw [hW j, norm_mul, norm_mul]
      _ = m j * q j := by
        rw [norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hpos, hBnorm j]
        norm_num
  have hcoords (j : Fin N) : (w j).re ^ 2 + (w j).im ^ 2 = ‖w j‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hpositiveAt (j : Fin N) : 0 < d.u j ^ 2 + e.u j ^ 2 := by
    change 0 < (w j).re ^ 2 + (w j).im ^ 2
    rw [hcoords j, hWnorm j]
    nlinarith [mul_pos (hm j) (hqpos j)]
  let j₀ : Fin N := ⟨0, by omega⟩
  have hpositive : 0 < ∑ j, (d.u j ^ 2 + e.u j ^ 2) := by
    have hle : d.u j₀ ^ 2 + e.u j₀ ^ 2 ≤ ∑ j, (d.u j ^ 2 + e.u j ^ 2) :=
      Finset.single_le_sum (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
        (Finset.mem_univ j₀)
    linarith [hpositiveAt j₀]
  have hBprod (z : ℂ) (hzr : ‖z‖ < r) :
      blaschke s z * blaschkeInv s z = 1 := by
    have hden : 1 - z * star s ≠ 0 := by
      simpa [c, mul_comm] using hzden z hzr
    unfold blaschke blaschkeInv
    field_simp [hzs z hzr, hden]
  have hsquare (z : ℂ) (hzr : ‖z‖ < r) :
      field v m d z ^ 2 + field v m e z ^ 2 = A n v m z ^ 2 := by
    calc
      field v m d z ^ 2 + field v m e z ^ 2 =
          (field v m d z + I * field v m e z) *
            (field v m d z - I * field v m e z) := by
        rw [← sq_sub_sq, mul_pow, Complex.I_sq]
        ring
      _ = (A n v m z * blaschke s z) *
          (A n v m z * blaschkeInv s z) := by
        rw [hfieldPlus z hzr, hfieldMinus z hzr]
      _ = A n v m z ^ 2 := by
        calc
          _ = A n v m z ^ 2 * (blaschke s z * blaschkeInv s z) := by ring
          _ = _ := by rw [hBprod z hzr]; ring
  refine ⟨d, e, ?_⟩
  refine { unit := hunit, tangent := htangent, positive := hpositive, square := ?_ }
  apply Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hrpos)
  intro z hz
  have hzr : ‖z‖ < r := by
    have hdist : dist z 0 < r := Metric.mem_ball.mp hz
    simpa [dist_zero_right] using hdist
  exact hsquare z hzr

end Krzyz.Trace
