module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

public section

/-!
# Krzyż's coefficient conjecture

For every positive Taylor order, the largest modulus of the coefficient of a
zero-free holomorphic map from the unit disk into the closed unit disk is
`2 / e`. Equality holds exactly for the rotations of the model exponential
displayed in `krzyz`. Functions are represented on all of ℂ; the hypotheses
and equality of functions concern only the open unit disk. The coefficient
is the iterated complex derivative at zero divided by `n!`.
-/

namespace PalomarKrzyz

/-- The sharp bound in every positive order, with both directions of the
equality classification. The upper bound on the function is non-strict. -/
theorem krzyz (n : ℕ) (hn : 1 ≤ n) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < ‖f z‖ ∧ ‖f z‖ ≤ 1) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ 2 / Real.exp 1 ∧
      (‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ = 2 / Real.exp 1 ↔
        ∃ ζ ε : ℂ, ‖ζ‖ = 1 ∧ ‖ε‖ = 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
          f z = ζ * Complex.exp (-((1 - (ε * z) ^ n) / (1 + (ε * z) ^ n)))) := by
  sorry

/-- The sharp constant is attained, even with the strict upper bound on the
function's modulus. This makes the order-by-order maximum explicit. -/
theorem coefficient_maximum (n : ℕ) (hn : 1 ≤ n) :
    IsGreatest {a : ℝ | ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < ‖f z‖ ∧ ‖f z‖ < 1) ∧
      ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ = a} (2 / Real.exp 1) := by
  sorry

end PalomarKrzyz
