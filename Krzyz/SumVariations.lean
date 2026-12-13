module

public import Krzyz.Moving

/-!
# The trace identity before extracting the coefficient

The two velocities give the same sum of squared fields and accelerations
as the common rotation. This is an identity of analytic germs in z.
-/

open Complex Filter Topology
@[expose] public section
noncomputable section
namespace Krzyz.Trace

variable {n N : ℕ} {v : Fin N → ℂ} {m : Fin N → ℝ} {d e : Direction N}

lemma field_spin (n : ℕ) (v : Fin N → ℂ) (m : Fin N → ℝ) (z : ℂ) :
    field v m (spin n N) z = A n v m z := by
  simp [field, spin, A, sub_eq_add_neg, add_comm]

lemma Pair.accelerations (p : Pair n v m d e) (z : ℂ) :
    acceleration v m d z + acceleration v m e z = acceleration v m (spin n N) z := by
  unfold acceleration
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hunit : (d.b j : ℂ) ^ 2 + (e.b j : ℂ) ^ 2 = 1 := by exact_mod_cast p.unit j
  have htangent : (d.b j : ℂ) * d.u j + (e.b j : ℂ) * e.u j = 0 := by exact_mod_cast p.tangent j
  simp only [spin, ofReal_zero, ofReal_one]
  calc
    _ = 2 * (d.b j * (d.u j : ℂ) + e.b j * (e.u j : ℂ)) * U (v j) z +
        I * m j * ((d.b j : ℂ) ^ 2 + (e.b j : ℂ) ^ 2) * U (v j) z * herglotz (v j) z := by ring
    _ = _ := by rw [hunit, htangent]; ring

def secondFn (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N) (z : ℂ) : ℂ :=
  iteratedDeriv 2 (fun t => family ξ v m d t z) 0

lemma regular_near (v : Fin N → ℂ) : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ j, v j * z ≠ 1 := by
  apply eventually_all.mpr
  intro j
  exact (continuousAt_const.mul (continuousAt_id' _) : ContinuousAt
    (fun z : ℂ => v j * z) 0).eventually_ne (by simp)

theorem Pair.sum_second (p : Pair n v m d e) (ξ : ℂ) :
    (fun z => secondFn ξ v m d z + secondFn ξ v m e z) =ᶠ[𝓝 (0 : ℂ)]
      secondFn ξ v m (spin n N) := by
  filter_upwards [regular_near v, p.square] with z hz hsq
  simp only [secondFn, second_at_zero _ _ _ hz, field_spin]
  rw [← add_mul, sub_add_sub_comm, ← mul_add, p.accelerations, hsq]

end Krzyz.Trace
