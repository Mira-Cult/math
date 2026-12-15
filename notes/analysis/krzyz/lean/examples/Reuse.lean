/-
Copyright (c) 2026 Mira.
SPDX-License-Identifier: MIT
-/
import Krzyz.Conclusion

/-! A downstream example using the published Krzyż theorem.
The exact Formal Conjectures compatibility shim is a separate Apache-2.0 file. -/

namespace Mira.KrzyzExample

/-- Derivative form of the coefficient bound, allowing the closed modulus cap. -/
theorem derivative_bound (degree : ℕ) (positive : 0 < degree)
    (function : ℂ → ℂ) (admissible : Krzyz.Published.Class function) :
    ‖iteratedDeriv degree function 0‖ ≤ (2 / Real.exp 1) * (degree.factorial : ℝ) := by
  have bound := (Krzyz.closed_bound (f := function) (n := degree) (by omega) admissible).1
  have factorial_pos : (0 : ℝ) < (degree.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos degree
  exact (div_le_iff₀ factorial_pos).mp (by
    simpa only [Krzyz.coeff, norm_div, Complex.norm_natCast] using bound)

end Mira.KrzyzExample

#print axioms Mira.KrzyzExample.derivative_bound
