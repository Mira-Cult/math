module

public import Krzyz.Jets
public import Krzyz.Kernel

open Filter Topology Complex

@[expose] public section
noncomputable section
namespace Krzyz.Jet

private lemma iteratedDeriv_eq_zero_of_coeff_eq_zero {n : ℕ} {f : ℂ → ℂ}
    (h : Krzyz.coeff n f = 0) : iteratedDeriv n f 0 = 0 := by
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  unfold Krzyz.coeff at h
  rcases (div_eq_zero_iff.mp h) with hn | hd
  · exact hn
  · exact (hfac hd).elim

private lemma exp_neg_coeff_of_zero_jet {d : ℕ} {r : ℂ → ℂ}
    (hr : AnalyticAt ℂ r 0) (hjet : ∀ j : ℕ, j ≤ d → Krzyz.coeff j r = 0) :
    ∀ j : ℕ, j ≤ d →
      Krzyz.coeff j (fun z => Complex.exp (-r z)) =
        Krzyz.coeff j (fun _ : ℂ => (1 : ℂ)) := by
  let F : ℂ → ℂ := fun z => Complex.exp (-r z)
  have hF : AnalyticAt ℂ F 0 := by
    dsimp [F]
    exact analyticAt_cexp.comp hr.neg
  have hr0 : r 0 = 0 := by
    have h := hjet 0 (by omega)
    simpa [Krzyz.coeff] using h
  have hball := hr.exists_ball_analyticOnNhd
  obtain ⟨R, hRpos, hR⟩ := hball
  have hder : deriv F =ᶠ[𝓝 (0 : ℂ)] fun z => -deriv r z * F z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hRpos] with z hz
    have hrz : AnalyticAt ℂ r z := hR z hz
    have hcomp := (Complex.hasDerivAt_exp (-r z)).comp z
      (hrz.neg.differentiableAt.hasDerivAt)
    have hchain : deriv (fun w => Complex.exp (-r w)) z =
        Complex.exp (-r z) * deriv (-r) z := hcomp.deriv
    simpa [F, deriv_neg, mul_comm] using hchain
  intro j hj
  obtain rfl | n := j
  · simp [Krzyz.coeff, hr0]
  · have hn : n + 1 ≤ d := by simpa using hj
    have hRder (i : ℕ) (hi : i ≤ n) : iteratedDeriv i (deriv r) 0 = 0 := by
      have hc := iteratedDeriv_eq_zero_of_coeff_eq_zero (hjet (i + 1) (by omega))
      simpa [iteratedDeriv_succ'] using hc
    have hprod : iteratedDeriv n (fun z => -deriv r z * F z) 0 = 0 := by
      have hmul := iteratedDeriv_mul (n := n)
        (f := fun z => (-1 : ℂ) * deriv r z) (g := F)
        ((analyticAt_const.mul hr.deriv).contDiffAt) hF.contDiffAt
      change iteratedDeriv n ((fun z => -deriv r z) * F) 0 = 0
      rw [show (fun z => -deriv r z) = (fun z => (-1 : ℂ) * deriv r z) by
        funext z; ring]
      rw [hmul]
      apply Finset.sum_eq_zero
      intro i hi
      have hi' : i ≤ n := by
        have hlt := Finset.mem_range.mp hi
        omega
      rw [iteratedDeriv_const_mul_field]
      simp [hRder i hi']
    have hFiter : iteratedDeriv (n + 1) F 0 = 0 := by
      rw [iteratedDeriv_succ']
      rw [hder.iteratedDeriv_eq n]
      exact hprod
    have hFcoeff : Krzyz.coeff (n + 1) F = 0 := by
      unfold Krzyz.coeff
      rw [hFiter]
      simp
    have hconstDeriv : iteratedDeriv (n + 1) (fun _ : ℂ => (1 : ℂ)) 0 = 0 := by
      simp [iteratedDeriv_succ']
    have hconst : Krzyz.coeff (n + 1) (fun _ : ℂ => (1 : ℂ)) = 0 := by
      unfold Krzyz.coeff
      rw [hconstDeriv]
      exact div_eq_zero_iff.mpr (Or.inl rfl)
    rw [show Krzyz.coeff (n + 1) F = Krzyz.coeff (n + 1) (fun z => Complex.exp (-r z)) by rfl,
      hFcoeff, hconst]

private lemma coeff_const_one (n : ℕ) :
    Krzyz.coeff n (fun _ : ℂ => (1 : ℂ)) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [Krzyz.coeff]
  | succ n =>
      have hder : iteratedDeriv (n + 1) (fun _ : ℂ => (1 : ℂ)) 0 = 0 := by
        simp [iteratedDeriv_succ']
      unfold Krzyz.coeff
      rw [hder]
      exact div_eq_zero_iff.mpr (Or.inl rfl)

private lemma coeff_fun_sum {k n : ℕ} (f : Fin k → ℂ → ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) 0) :
    Krzyz.coeff n (fun z => ∑ i, f i z) = ∑ i, Krzyz.coeff n (f i) := by
  have hiter := iteratedDeriv_fun_sum (I := Finset.univ) (n := n) (x := (0 : ℂ))
    (fun i _ => (hf i).contDiffAt)
  unfold Krzyz.coeff
  rw [hiter]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]

private lemma coeff_herglotz {j : ℕ} (u : ℂ) (hj : 1 ≤ j) :
    Krzyz.coeff j (fun z => Krzyz.herglotz u z) = 2 * u ^ j := by
  have hrec := Krzyz.coeff_herglotz_mul j
    (f := fun _ : ℂ => (1 : ℂ)) analyticAt_const u
  have hsum : (∑ k ∈ Finset.range j,
      Krzyz.coeff (j - (k + 1)) (fun _ : ℂ => (1 : ℂ)) * u ^ (k + 1)) = u ^ j := by
    rw [Finset.sum_eq_single (j - 1)]
    · have hp : (j - 1) + 1 = j := by omega
      simp [coeff_const_one, hp]
    · intro k hk hkn
      have hklt : k < j := Finset.mem_range.mp hk
      have hne : j - (k + 1) ≠ 0 := by omega
      simp [coeff_const_one, hne]
    · intro hnot
      exfalso
      apply hnot
      exact Finset.mem_range.mpr (Nat.sub_lt hj (by omega))
  have hrec' : Krzyz.coeff j (fun z => Krzyz.herglotz u z * 1) =
      Krzyz.coeff j (fun _ : ℂ => (1 : ℂ)) + 2 * u ^ j := by
    simpa [hsum] using hrec
  have hconst : Krzyz.coeff j (fun _ : ℂ => (1 : ℂ)) = 0 := by
    have hj0 : j ≠ 0 := by omega
    rw [coeff_const_one]
    simp [hj0]
  have hrewrite : (fun z => Krzyz.herglotz u z * 1) =
      (fun z => Krzyz.herglotz u z) := by funext z; simp
  have hcoeffeq : Krzyz.coeff j (fun z => Krzyz.herglotz u z * 1) =
      Krzyz.coeff j (fun z => Krzyz.herglotz u z) := congrArg (Krzyz.coeff j) hrewrite
  rw [hcoeffeq, hconst] at hrec'
  simpa using hrec'

theorem match_kernel {d k : ℕ} {p : ℂ → ℂ} (v : Fin k → ℂ) (m : Fin k → ℝ)
    (him : (p 0).im = 0) (hs : ∑ i, m i = (p 0).re)
    (hc : ∀ j : ℕ, 1 ≤ j → j ≤ d →
      Krzyz.coeff j p = 2 * ∑ i, (m i : ℂ) * (v i ^ j)) :
    Match d p (fun z => ∑ i, (m i : ℂ) * Krzyz.herglotz (v i) z) := by
  let q : ℂ → ℂ := fun z => ∑ i, (m i : ℂ) * Krzyz.herglotz (v i) z
  have hterm (i : Fin k) : AnalyticAt ℂ (fun z => (m i : ℂ) * Krzyz.herglotz (v i) z) 0 :=
    analyticAt_const.mul (Krzyz.herglotz_analyticAt (v i))
  have hq : AnalyticAt ℂ q 0 := by
    dsimp [q]
    exact Finset.analyticAt_fun_sum _ fun i _ => hterm i
  have hsum (j : ℕ) : Krzyz.coeff j q =
      ∑ i, Krzyz.coeff j (fun z => (m i : ℂ) * Krzyz.herglotz (v i) z) := by
    dsimp [q]
    exact coeff_fun_sum _ hterm
  have hp0 : p 0 = ∑ i, (m i : ℂ) := by
    apply Complex.ext
    · simpa [Complex.re_sum] using hs.symm
    · simpa [Complex.im_sum] using him
  have hq0 : q 0 = ∑ i, (m i : ℂ) := by
    dsimp [q]
    simp [Krzyz.herglotz]
  intro j hj
  by_cases hzero : j = 0
  · subst j
    have hcp : Krzyz.coeff 0 p = p 0 := by simp [Krzyz.coeff]
    have hcq : Krzyz.coeff 0 q = q 0 := by simp [Krzyz.coeff]
    rw [hcp, hcq, hp0, hq0]
  · have hjpos : 1 ≤ j := by omega
    have hqcoeff : Krzyz.coeff j q = 2 * ∑ i, (m i : ℂ) * v i ^ j := by
      rw [hsum]
      calc
        (∑ i, Krzyz.coeff j (fun z => (m i : ℂ) * Krzyz.herglotz (v i) z)) =
            ∑ i, (m i : ℂ) * Krzyz.coeff j (fun z => Krzyz.herglotz (v i) z) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [Krzyz.coeff_const_mul]
        _ = ∑ i, 2 * ((m i : ℂ) * v i ^ j) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [coeff_herglotz (v i) hjpos]
              ring
        _ = 2 * ∑ i, (m i : ℂ) * v i ^ j := by rw [Finset.mul_sum]
    rw [hc j hjpos (by omega), hqcoeff]

theorem match_exp_neg {d : ℕ} {p q : ℂ → ℂ}
    (hp : AnalyticAt ℂ p 0) (hq : AnalyticAt ℂ q 0) (h : Match d p q) :
    Match d (fun z => Complex.exp (-p z)) (fun z => Complex.exp (-q z)) := by
  let r : ℂ → ℂ := fun z => p z - q z
  have hr : AnalyticAt ℂ r 0 := by dsimp [r]; exact hp.sub hq
  have hjet (j : ℕ) (hj : j ≤ d) : Krzyz.coeff j r = 0 := by
    change Krzyz.coeff j (fun z => p z + -q z) = 0
    have hadd : Krzyz.coeff j (fun z => p z + -q z) =
        Krzyz.coeff j p + Krzyz.coeff j (-q) := Krzyz.coeff_add hp hq.neg
    have hneg : -q = fun z => (-1 : ℂ) * q z := by
      funext z
      change -q z = (-1 : ℂ) * q z
      ring
    have hnegCoeff : Krzyz.coeff j (-q) = -Krzyz.coeff j q := by
      rw [hneg, Krzyz.coeff_const_mul]
      ring
    rw [hadd, hnegCoeff, h j hj]
    ring
  let u : ℂ → ℂ := fun z => Complex.exp (-q z)
  let v : ℂ → ℂ := fun z => Complex.exp (-r z) - 1
  have hu : AnalyticAt ℂ u 0 := by dsimp [u]; exact analyticAt_cexp.comp hq.neg
  have hv : AnalyticAt ℂ v 0 := by
    dsimp [v]
    exact (analyticAt_cexp.comp hr.neg).sub analyticAt_const
  have hvjet : ∀ j : ℕ, j ≤ d → Krzyz.coeff j v = 0 := by
    intro j hj
    have he := exp_neg_coeff_of_zero_jet hr hjet j hj
    have hE : AnalyticAt ℂ (fun z => Complex.exp (-r z)) 0 := analyticAt_cexp.comp hr.neg
    have hV : v = (fun z => Complex.exp (-r z)) + (fun _ : ℂ => (-1 : ℂ)) := by
      funext z
      dsimp [v]
      ring
    have hconstNeg : Krzyz.coeff j (fun _ : ℂ => (-1 : ℂ)) =
        -Krzyz.coeff j (fun _ : ℂ => (1 : ℂ)) := by
      have hfun : (fun _ : ℂ => (-1 : ℂ)) = fun z => (-1 : ℂ) * (1 : ℂ) := by
        funext z
        ring
      rw [hfun, Krzyz.coeff_const_mul]
      ring
    rw [hV]
    change Krzyz.coeff j (fun z => Complex.exp (-r z) + (-1 : ℂ)) = 0
    have hadd : Krzyz.coeff j (fun z => Complex.exp (-r z) + (-1 : ℂ)) =
        Krzyz.coeff j (fun z => Complex.exp (-r z)) +
          Krzyz.coeff j (fun _ : ℂ => (-1 : ℂ)) :=
      Krzyz.coeff_add hE analyticAt_const
    rw [hadd, he, hconstNeg]
    ring
  have hprodAnalytic : AnalyticAt ℂ (fun z => u z * v z) 0 := hu.mul hv
  have hprodcoeff : ∀ j : ℕ, j ≤ d → Krzyz.coeff j (fun z => u z * v z) = 0 := by
    intro j hj
    have hviter (k : ℕ) (hk : k ≤ d) : iteratedDeriv k v 0 = 0 :=
      iteratedDeriv_eq_zero_of_coeff_eq_zero (hvjet k hk)
    have hiter : iteratedDeriv j (fun z => u z * v z) 0 = 0 := by
      change iteratedDeriv j (u * v) 0 = 0
      rw [iteratedDeriv_mul (hu.contDiffAt) (hv.contDiffAt)]
      apply Finset.sum_eq_zero
      intro i hi
      have hi' : i ≤ j := by
        have hlt := Finset.mem_range.mp hi
        omega
      have hj' : j - i ≤ d := by omega
      simp [hviter (j - i) hj']
    unfold Krzyz.coeff
    rw [hiter]
    simp
  have hdecomp : (fun z => Complex.exp (-p z)) =
      fun z => Complex.exp (-q z) + u z * v z := by
    funext z
    dsimp [u, v, r]
    calc
      Complex.exp (-p z) = Complex.exp (-q z) * Complex.exp (-(p z - q z)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      _ = Complex.exp (-q z) +
          Complex.exp (-q z) * (Complex.exp (-(p z - q z)) - 1) := by ring
  intro j hj
  rw [hdecomp]
  have hadd : Krzyz.coeff j (fun z => Complex.exp (-q z) + u z * v z) =
      Krzyz.coeff j (fun z => Complex.exp (-q z)) + Krzyz.coeff j (u * v) :=
    Krzyz.coeff_add (analyticAt_cexp.comp hq.neg) hprodAnalytic
  have hprodzero := hprodcoeff j hj
  change Krzyz.coeff j (u * v) = 0 at hprodzero
  rw [hadd, hprodzero]
  simp

theorem match_exp_neg_atom {d k : ℕ} {p : ℂ → ℂ} {v : Fin k → ℂ} {m : Fin k → ℝ}
    (hp : AnalyticAt ℂ p 0) (him : (p 0).im = 0)
    (hs : ∑ i, m i = (p 0).re)
    (hc : ∀ j : ℕ, 1 ≤ j → j ≤ d →
      Krzyz.coeff j p = 2 * ∑ i, (m i : ℂ) * (v i ^ j)) :
    Match d (fun z => Complex.exp (-p z)) (Krzyz.Trace.atomFn 1 v m) := by
  let q : ℂ → ℂ := fun z => ∑ i, (m i : ℂ) * Krzyz.herglotz (v i) z
  have hq : AnalyticAt ℂ q 0 := by
    dsimp [q]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul (Krzyz.herglotz_analyticAt (v i))
  have hm : Match d p q := by
    have hmatch := match_kernel (p := p) v m him hs hc
    simpa [q] using hmatch
  have h := match_exp_neg hp hq hm
  have hfun : (fun z => Complex.exp (-q z)) = Krzyz.Trace.atomFn 1 v m := by
    funext z
    simp [q, Krzyz.Trace.atomFn]
  rw [← hfun]
  exact h

end Krzyz.Jet
