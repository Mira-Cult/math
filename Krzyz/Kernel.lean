module

public import Krzyz.Statement
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace Krzyz

def herglotz (u z : ℂ) : ℂ := (1 + u * z) / (1 - u * z)

lemma coeff_add {n : ℕ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    coeff n (fun z => f z + g z) = coeff n f + coeff n g := by
  have hi := iteratedDeriv_add (n := n) hf.contDiffAt hg.contDiffAt
  change iteratedDeriv n (f + g) 0 / (n.factorial : ℂ) = _
  rw [hi]
  simp only [coeff]
  ring

lemma coeff_const_mul (n : ℕ) (u : ℂ) (f : ℂ → ℂ) :
    coeff n (fun z => u * f z) = u * coeff n f := by
  have hi := iteratedDeriv_const_mul_field (n := n) (x := (0 : ℂ)) u f
  dsimp [coeff]
  rw [hi]
  ring

lemma coeff_id_mul_shift (n : ℕ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    coeff (n + 1) (fun z => z * g z) = coeff n g := by
  unfold coeff
  have hpow : ContDiffAt ℂ (n + 1) (fun z : ℂ => z ^ 1) 0 := by fun_prop
  rw [show (fun z : ℂ => z * g z) = (fun z => z ^ 1) * g by
    funext z; simp]
  rw [iteratedDeriv_mul hpow hg.contDiffAt]
  simp only [iteratedDeriv_fun_pow_zero]
  simp [Nat.factorial_succ]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

lemma herglotz_analyticAt (u : ℂ) : AnalyticAt ℂ (herglotz u) 0 := by
  have hnum : AnalyticAt ℂ (fun z : ℂ => 1 + u * z) 0 := by fun_prop
  have hden : AnalyticAt ℂ (fun z : ℂ => 1 - u * z) 0 := by fun_prop
  have hden0 : (fun z : ℂ => 1 - u * z) 0 ≠ 0 := by simp
  change AnalyticAt ℂ ((fun z : ℂ => 1 + u * z) / (fun z => 1 - u * z)) 0
  exact hnum.div hden hden0

lemma herglotz_mul_identity_eventually {u : ℂ} {f : ℂ → ℂ} :
    (fun z => herglotz u z * f z) =ᶠ[𝓝 (0 : ℂ)]
      (fun z => f z + u * z * (f z + herglotz u z * f z)) := by
  have hc : ContinuousAt (fun z : ℂ => 1 - u * z) 0 := by fun_prop
  have hn : ∀ᶠ z : ℂ in 𝓝 0, 1 - u * z ≠ 0 := hc.eventually_ne (by simp)
  filter_upwards [hn] with z hz
  simp only [herglotz]
  field_simp [hz]
  ring

lemma coeff_recurrence (n : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (u : ℂ) :
    coeff (n + 1) (fun z => herglotz u z * f z) =
      coeff (n + 1) f + u * (coeff n f + coeff n (fun z => herglotz u z * f z)) := by
  let H : ℂ → ℂ := fun z => herglotz u z * f z
  have hH : AnalyticAt ℂ H 0 := by
    dsimp [H]
    exact (herglotz_analyticAt u).mul hf
  have hsum : AnalyticAt ℂ (fun z => f z + H z) 0 := hf.add hH
  have hscale : AnalyticAt ℂ (fun z => u * z * (f z + H z)) 0 := by
    have hu : AnalyticAt ℂ (fun z : ℂ => u * z) 0 := analyticAt_const.mul analyticAt_id
    exact hu.mul hsum
  have hmain :
      coeff (n + 1) H = coeff (n + 1) f + coeff (n + 1) (fun z => u * z * (f z + H z)) := by
    have hi := herglotz_mul_identity_eventually (u := u) (f := f)
    have hiter := hi.iteratedDeriv_eq (n + 1)
    have hiter' : iteratedDeriv (n + 1) H 0 =
        iteratedDeriv (n + 1) (fun z => f z + u * z * (f z + H z)) 0 := by
      simpa [H] using hiter
    unfold coeff
    rw [hiter', iteratedDeriv_fun_add hf.contDiffAt hscale.contDiffAt, add_div]
  have hzshift :
      coeff (n + 1) (fun z => u * z * (f z + H z)) =
        u * coeff n (fun z => f z + H z) := by
    have hfn : (fun z : ℂ => u * z * (f z + H z)) =
        (fun z => u * (z * (f z + H z))) := by funext z; ring
    rw [hfn, coeff_const_mul]
    exact congrArg (fun c : ℂ => u * c) (coeff_id_mul_shift n hsum)
  rw [hzshift, coeff_add hf hH] at hmain
  simpa [H] using hmain

/-- The coefficient recursion for multiplication by the Herglotz kernel. -/
theorem coeff_herglotz_mul (n : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (u : ℂ) :
    coeff n (fun z => herglotz u z * f z) =
      coeff n f + 2 * ∑ k ∈ Finset.range n,
        coeff (n - (k + 1)) f * u ^ (k + 1) := by
  induction n with
  | zero =>
      simp [coeff, herglotz]
  | succ n ih =>
      rw [coeff_recurrence n hf u, ih]
      have hsum :
          (∑ k ∈ Finset.range (n + 1),
            coeff ((n + 1) - (k + 1)) f * u ^ (k + 1)) =
          coeff n f * u + ∑ k ∈ Finset.range n,
            coeff (n - (k + 1)) f * u ^ (k + 2) := by
        rw [Finset.sum_range_succ']
        simp [Nat.succ_sub_succ_eq_sub, Nat.add_comm, Nat.add_left_comm]
        ring
      rw [hsum]
      simp_rw [show ∀ k : ℕ, coeff (n - (k + 1)) f * u ^ (k + 2) =
          (coeff (n - (k + 1)) f * u ^ (k + 1)) * u from
        fun k => by rw [pow_succ u (k + 1), mul_assoc]]
      rw [← Finset.sum_mul]
      ring

end Krzyz
