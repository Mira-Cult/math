module

public import Krzyz.Data
public import Krzyz.DensityIdentity
public import Krzyz.AverageCorrection
public import Krzyz.Fubini
public import Krzyz.CoeffMoment

/-!
# The three moment identities for the selected graph

The first identity supplied here is the pairing with a single branch.
Assembly of all translates uses (3) off the countable endpoint set.
The model mean is the only integral required from the test function.
-/

open Set MeasureTheory Real
@[expose] public section
noncomputable section
namespace Krzyz.Phase.Graph.Reps

variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {g : Graph a n} (s : g.Reps)
    {ψ L : ℝ → ℝ}

theorem abs_test_le_one (h : Average.Test (fun x => ψ x - cos x) ψ L) (x : ℝ) :
    |ψ x - cos x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [h.nonneg x, Real.cos_le_one x], h.F_le_one x⟩

theorem continuous_average (h : Average.Test (fun x => ψ x - cos x) ψ L) (i : Fin N) :
    Continuous ((s.data ψ).H i) :=
  Average.H_continuous _ _ h.cont_F (abs_test_le_one h)

theorem continuous_K (h : Average.Test (fun x => ψ x - cos x) ψ L) (i : Fin N) :
    ContinuousOn ((s.data ψ).K i) (s.pieces i) :=
  ((h.cont_F.add h.cont).sub (s.continuous_average h i)).continuousOn

/-- Equation (5) for all the representatives at once. -/
theorem pairing (h : Average.Test (fun x => ψ x - cos x) ψ L) :
    (s.data ψ).TracePairing s.realTrace := by
  intro i
  exact (Average.fubini (h := s.realTrace i) (s.L_lt_R i)
    (g.integrable_ρ (s.L i) (s.R i)) h.cont_F (abs_test_le_one h)
    (fun _ hx => Average.primitive_mass hx) (fun _ hx => s.realTrace_of_mem i hx)
    (fun _ ht => (s.slit i).hilbert ht)).2.2

theorem moments (hnorm : Normalized n f) (h : Average.Test (fun x => ψ x - cos x) ψ L)
    (hmean : (∫ x in (0 : ℝ)..2 * π, ψ x - cos x) = 2 * π / exp 1) :
    (s.data ψ).Moments n ‖coeff n f‖ := by
  obtain ⟨X, hX⟩ := primary a g.hn
  have hcoeff := g.cosine_moment hX hnorm 0
  rw [zero_add] at hcoeff
  refine Period.moments_of_short_period (s.data ψ) (c := s.c) g.hn
    Filter.EventuallyEq.rfl h.cont_F h.period_F s.integrable_realTrace s.density
    (s.pairing h) (fun i => (s.continuous_average h i).continuousOn) ?_ hmean hcoeff
  intro i
  obtain ⟨C, hc⟩ := (isCompact_Icc (a := s.L i) (b := s.R i)).exists_bound_of_continuousOn
    (s.continuous_average h i).continuousOn
  exact ⟨C, fun x hx => hc x (Ioo_subset_Icc_self hx)⟩

end Krzyz.Phase.Graph.Reps
