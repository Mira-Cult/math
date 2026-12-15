module

public import Krzyz.JetLimit
public import Krzyz.SupportJet
public import Krzyz.JetExtremal
public import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Recovering the extremizer from its finite jets

The same first variation bounds the number of atoms in every sufficiently
long jet. Compactness then gives one set of parameters realizing all the
coefficients. Taylor's formula identifies the original function on the
whole disk, including in the equality case.
-/

open Set Krzyz.Trace
@[expose] public section
namespace Krzyz.Jet

theorem disk_eq_of_coeff {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (he : ∀ j, coeff j f = coeff j g) :
    EqOn f g (Metric.ball 0 1) := by
  intro z hz
  rw [← Complex.taylorSeries_eq_on_ball hf hz, ← Complex.taylorSeries_eq_on_ball hg hz]
  refine tsum_congr fun j => ?_
  have hh : iteratedDeriv j f 0 = iteratedDeriv j g 0 :=
    (div_left_inj' (by exact_mod_cast (Nat.factorial_ne_zero j) : (j.factorial : ℂ) ≠ 0)).mp (he j)
  rw [hh]

theorem represents_maxima {n : ℕ} (hn : 1 ≤ n) (hj : AtomicJets) :
    RepresentsMaxima n := by
  intro f hf hnorm
  obtain ⟨L, cut⟩ := exists_cutoff n
  obtain ⟨k, hk, p, hp, he⟩ := match_all (small_jets hn hj hf hnorm cut)
  have eq := disk_eq_of_coeff hf.1.1
    (atomFn_analyticOn (ξ := 1) p.1 p.2 hp.1).differentiableOn he
  obtain ⟨j, hjk, -, ⟨a⟩⟩ := compress hp.1 hp.2.1
  let b : Atoms j f :=
    ⟨a.node, a.distinct, a.unit, a.mass, a.positive, fun z hz =>
      (eq hz).trans (a.repr z hz)⟩
  have hjpos : 1 ≤ j := by
    by_contra! hh
    obtain rfl : j = 0 := by omega
    have he₀ := b.repr 0 (Metric.mem_ball_self zero_lt_one)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, neg_zero, Complex.exp_zero] at he₀
    have hl := (hf.1.2 0 (Metric.mem_ball_self zero_lt_one)).2
    simp [he₀] at hl
  exact ⟨j, hjpos, hjk.trans hk, ⟨b⟩⟩

end Krzyz.Jet
