module

public import Krzyz.Conclusion

public section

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
  exact Krzyz.closed_bound hn ⟨hf, hb⟩

/-- The sharp constant is attained, even with the strict upper bound on the
function's modulus. This makes the order-by-order maximum explicit. -/
theorem coefficient_maximum (n : ℕ) (hn : 1 ≤ n) :
    IsGreatest {a : ℝ | ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < ‖f z‖ ∧ ‖f z‖ < 1) ∧
      ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ = a} (2 / Real.exp 1) := by
  have h := Krzyz.coefficient_maximum hn
  simpa only [Krzyz.Admissible, Krzyz.coeff, and_assoc] using h

end PalomarKrzyz
