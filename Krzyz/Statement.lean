module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The coefficient problem on the open disk

Here is the sharp coefficient conjecture. Equality of the functions
is required only on the disk. Their values outside it are arbitrary.
-/

@[expose] public section
noncomputable section
namespace Krzyz

def Admissible (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < ‖f z‖ ∧ ‖f z‖ < 1

def coeff (n : ℕ) (f : ℂ → ℂ) : ℂ := iteratedDeriv n f 0 / (n.factorial : ℂ)

def model (n : ℕ) (ζ ε z : ℂ) : ℂ :=
  ζ * Complex.exp (-((1 - (ε * z) ^ n) / (1 + (ε * z) ^ n)))

def IsRotation (n : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ ζ ε : ℂ, ‖ζ‖ = 1 ∧ ‖ε‖ = 1 ∧ Set.EqOn f (model n ζ ε) (Metric.ball 0 1)

def IsExtremal (n : ℕ) (f : ℂ → ℂ) : Prop :=
  Admissible f ∧ ∀ g, Admissible g → ‖coeff n g‖ ≤ ‖coeff n f‖

/-- The full statement, including necessity and sufficiency for equality. -/
def Conjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ f, Admissible f →
    ‖coeff n f‖ ≤ 2 / Real.exp 1 ∧
      (‖coeff n f‖ = 2 / Real.exp 1 ↔ IsRotation n f)

end Krzyz
