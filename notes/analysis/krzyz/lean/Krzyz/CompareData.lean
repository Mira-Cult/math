module

public import Krzyz.Primitive
public import Krzyz.GapMonotone
public import Krzyz.AverageRegularity

/-!
# The real-variable inputs for the comparison

After the model calculation the only functions needed are the model
height ψ, its correction F, and the real primitive L. The quantities
below use the real variable on the whole line.
-/

open MeasureTheory Real Set
open Krzyz.Profile (R)
@[expose] public section
noncomputable section
namespace Krzyz.Average

def central (ψ : ℝ → ℝ) : ℝ → ℝ := (Ioo (-R) R).indicator ψ

def diff (L : ℝ → ℝ) (l r x t : ℝ) : ℝ :=
  (L t - L x) / ((t - x) * W l r t)

def correction (F ψ : ℝ → ℝ) (l r x : ℝ) : ℝ :=
  F x + ψ x - H l r F x

/-- The output of the complex analytic calculation, (C). -/
def Formula (F ψ L : ℝ → ℝ) : Prop :=
  ∀ ⦃l r x : ℝ⦄, x ∈ Ioo l r →
    IntegrableOn (diff L l r x) (Ioo l r) ∧
    (F x + central ψ x) - H l r (fun t => F t + central ψ t) x =
      W l r x / π * (∫ t in Ioo l r, diff L l r x t)

/-- The sign of a nonempty right-hand tail of the divided difference. -/
def RightTail (L : ℝ → ℝ) : Prop :=
  ∀ ⦃l r x : ℝ⦄, l < x → -4 ≤ x → x < R → R < r →
    0 < ∫ t in Ioo R r, L t / ((t - x) * W l r t)

structure Test (F ψ L : ℝ → ℝ) : Prop where
  eq : ∀ x, F x = ψ x - Real.cos x
  cont : Continuous ψ
  even : Function.Even ψ
  period : Function.Periodic ψ (2 * π)
  nonneg : ∀ t, 0 ≤ ψ t
  active : ∀ t, 0 < ψ t ↔ ∃ k : ℤ, t - (k : ℝ) * (2 * π) ∈ Ioo (-R) R
  odd : Function.Odd L
  flat : ∀ t ∈ Icc (-R) R, L t = 0
  increasing : StrictMonoOn L (Icc R (2 * π - R + 3 / 10))
  formula : Formula F ψ L
  tail : RightTail L

end Krzyz.Average
