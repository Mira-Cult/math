module

public import Krzyz.AtomicJets
public import Krzyz.ClassicalInputs
public import Krzyz.ModelTest

/-!
# Krzyż's coefficient conjecture

The first variation and exact finite Taylor data give attainment and
finite support. The phase construction at a minimum-support maximizer
then gives the bound and characterizes every equality case.
-/

@[expose] public section
noncomputable section
namespace Krzyz

/-- Attainment with the non-strict bound in MSUV15. -/
theorem classical_attainment {n : ℕ} (hn : 1 ≤ n) : Published.Attainment n :=
  Jet.attainment hn Jet.atomic_jets

/-- Representation of a normalized maximizer as in MSUV15, equation (4). -/
theorem classical_representation {n : ℕ} (hn : 1 ≤ n) : Published.Representation n :=
  Jet.representation hn Jet.atomic_jets

/-- The sharp coefficient bound and both directions of the equality case. -/
theorem krzyz : Conjecture := by
  intro n hn f hf
  exact conclusion_of_phase hn (Jet.exists_extremal hn Jet.atomic_jets)
    (Jet.represents_maxima hn Jet.atomic_jets) (phase_of_period hn (period_construction n)) hf

/-- In particular the supremum in every positive degree is a maximum. -/
theorem coefficient_maximum {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest {x : ℝ | ∃ f : ℂ → ℂ, Admissible f ∧ ‖coeff n f‖ = x} (2 / Real.exp 1) := by
  refine ⟨⟨model n 1 1, model_admissible hn norm_one norm_one, ?_⟩, ?_⟩
  · exact norm_coeff_of_rotation hn ⟨1, 1, norm_one, norm_one, fun _ _ => rfl⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact (krzyz n hn f hf).1

/-- The same bound and equality cases when the upper norm bound is
non-strict. A function taking a value of modulus one inside the disk
is constant there, hence cannot attain equality in positive degree. -/
theorem closed_bound {n : ℕ} (hn : 1 ≤ n) {f : ℂ → ℂ}
    (hf : Published.Class f) :
    ‖coeff n f‖ ≤ 2 / Real.exp 1 ∧
      (‖coeff n f‖ = 2 / Real.exp 1 ↔ IsRotation n f) := by
  rcases Published.strict_or_zero hn hf with ha|hz
  · exact krzyz n hn f ha
  have hl : ‖coeff n f‖ < 2 / Real.exp 1 := by rw [hz, norm_zero]; positivity
  exact ⟨hl.le, fun he => (hl.ne he).elim, norm_coeff_of_rotation hn⟩

end Krzyz
