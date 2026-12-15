module

public import Krzyz.TraceData

/-!
# Differentiating along a straight atomic variation

All derivatives in the path parameter are complex derivatives of germs.
No boundary integrals are differentiated.
-/

open Complex Filter Topology
@[expose] public section
noncomputable section
namespace Krzyz.Trace

variable {N : ℕ} {v : Fin N → ℂ} {m : Fin N → ℝ} {ξ z t : ℂ}

def moving (v b t : ℂ) : ℂ := v * exp (I * t * b)

def velocity (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N) (z t : ℂ) : ℂ :=
  (d.c : ℂ) + ∑ j, (((m j : ℂ) + t * d.u j) * d.b j *
    U (moving (v j) (d.b j) t) z + I * d.u j * herglotz (moving (v j) (d.b j) t) z)

def acceleration (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N) (z : ℂ) : ℂ :=
  ∑ j, (2 * d.b j * d.u j * U (v j) z +
    I * m j * (d.b j : ℂ) ^ 2 * U (v j) z * herglotz (v j) z)

lemma moving_mul_deriv (v b z t : ℂ) :
    HasDerivAt (fun w => moving v b w * z) (I * b * (moving v b t * z)) t := by
  have h := (((((hasDerivAt_id' t).const_mul I).mul_const b).cexp).const_mul v).mul_const z
  convert h using 1
  · rfl
  unfold moving
  ring

lemma kernel_deriv {v b : ℂ} (h : moving v b t * z ≠ 1) :
    HasDerivAt (fun w => herglotz (moving v b w) z)
      (-I * b * U (moving v b t) z) t := by
  have hd := moving_mul_deriv v b z t
  have he := (hd.const_add 1).fun_div (hd.const_sub 1) (sub_ne_zero.mpr h.symm)
  convert he using 1
  · rfl
  unfold U
  ring

lemma angular_deriv {v b : ℂ} (h : moving v b t * z ≠ 1) :
    HasDerivAt (fun w => U (moving v b w) z)
      (I * b * U (moving v b t) z * herglotz (moving v b t) z) t := by
  have hd := moving_mul_deriv v b z t
  have hn := sub_ne_zero.mpr h.symm
  have he := (hd.const_mul (-2)).fun_div ((hd.const_sub 1).pow 2) (pow_ne_zero _ hn)
  convert he using 1
  · rfl
  unfold U herglotz
  simp only [Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  ring

lemma velocity_deriv (d : Direction N) (h : ∀ j, v j * z ≠ 1) :
    HasDerivAt (velocity v m d z) (acceleration v m d z) 0 := by
  unfold velocity acceleration
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum
  intro j _
  have hn : moving (v j) (d.b j) 0 * z ≠ 1 := by simpa [moving] using h j
  have hv := (angular_deriv hn)
  have hu := kernel_deriv hn
  have hmu := (((hasDerivAt_id' (0 : ℂ)).mul_const (d.u j : ℂ)).const_add
    (m j : ℂ)).mul_const (d.b j : ℂ)
  convert (hmu.fun_mul hv).fun_add (hu.const_mul (I * d.u j)) using 1
  simp only [moving, mul_zero, zero_mul, exp_zero, mul_one]
  ring_nf
  simp [I_sq]
  ring

lemma velocity_zero (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N) (z : ℂ) :
    velocity v m d z 0 = field v m d z := by
  simp [velocity, moving, field]

lemma family_zero (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N) :
    family ξ v m d 0 = atomFn ξ v m := by
  funext z
  simp [family, atomFn]

lemma family_deriv (ξ : ℂ) (d : Direction N) (h : ∀ j, moving (v j) (d.b j) t * z ≠ 1) :
    HasDerivAt (fun w => family ξ v m d w z)
      (I * velocity v m d z t * family ξ v m d t z) t := by
  let J (j : Fin N) (w : ℂ) :=
    ((m j : ℂ) + w * d.u j) * herglotz (moving (v j) (d.b j) w) z
  let L (j : Fin N) := ((m j : ℂ) + t * d.u j) * d.b j * U (moving (v j) (d.b j) t) z +
    I * d.u j * herglotz (moving (v j) (d.b j) t) z
  have hd (j : Fin N) : HasDerivAt (J j) (-I * L j) t := by
    have hu := ((hasDerivAt_id' t).mul_const (d.u j : ℂ)).const_add (m j : ℂ)
    convert hu.fun_mul (kernel_deriv (h j)) using 1
    unfold L
    ring_nf
    simp [I_sq]
  have he := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hd j)
  rw [← Finset.mul_sum] at he
  have hξ := (((hasDerivAt_id' t).const_mul I).mul_const (d.c : ℂ)).cexp.const_mul ξ
  convert hξ.fun_mul he.neg.cexp using 1
  · rfl
  change I * ((d.c : ℂ) + ∑ j, L j) * (ξ * exp (I * t * d.c) * exp (-(∑ j, J j t))) = _
  simp only [Pi.neg_apply]
  ring

lemma second_at_zero (ξ : ℂ) (m : Fin N → ℝ) (d : Direction N) (h : ∀ j, v j * z ≠ 1) :
    iteratedDeriv 2 (fun w => family ξ v m d w z) 0 =
      (I * acceleration v m d z - field v m d z ^ 2) * atomFn ξ v m z := by
  have h0 : ∀ j, moving (v j) (d.b j) 0 * z ≠ 1 := by simpa [moving] using h
  have he : deriv (fun w => family ξ v m d w z) =ᶠ[𝓝 (0 : ℂ)]
      fun t => I * velocity v m d z t * family ξ v m d t z := by
    have hdom : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j, moving (v j) (d.b j) t * z ≠ 1 :=
      eventually_all.mpr fun j => (moving_mul_deriv (v j) (d.b j) z 0).continuousAt.eventually_ne (h0 j)
    exact hdom.mono fun _ ht => (family_deriv ξ d (m := m) ht).deriv
  have hd := ((velocity_deriv d (m := m) h).const_mul I).fun_mul (family_deriv ξ d (m := m) h0)
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one, he.deriv_eq,
    hd.deriv, velocity_zero, family_zero]
  ring_nf
  simp [I_sq]
  ring

end Krzyz.Trace
