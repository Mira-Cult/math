module

public import Krzyz.Profile
public import Krzyz.Extend
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Notation for the contour proof of the Abel estimate

The factor b + 4 normalizes the vertical ray through b. The square
root is the principal branch, approached from below in the variable
b - z. The point values at the singular endpoints do not affect the
integrals.
-/

open Set MeasureTheory Real
open Krzyz.Profile (R)
@[expose] public section
noncomputable section
namespace Krzyz.Abel

def k (b t : ℝ) : ℝ := (b + 4) / ((t + 4) * Real.sqrt (b - t))

def kernel (b : ℝ) (z : ℂ) : ℂ :=
  ((b : ℂ) + 4) / ((z + 4) * (((b : ℂ) - z) ^ (1 / 2 : ℂ)))

def J (s p : ℝ → ℝ) (b : ℝ) : ℝ := ∫ t in R..b, (s t - p t) * k b t

def F (b : ℝ) : ℝ := ∫ t in π..b, 2 / t * k b t

def C : ℝ := Real.cosh 1

def majorant (y : ℝ) : ℝ :=
  C * Real.exp (-y) + (Real.exp 1 - 1 - C) * Real.exp (-2*y)

def ray (V : ℂ → ℂ) (b x : ℝ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), V ((x : ℂ) + y * Complex.I) *
    kernel b ((x : ℂ) + y * Complex.I) * Complex.I

/-- The three estimates in (3), including the boundary. -/
structure Bounds (V : ℂ → ℂ) : Prop where
  norm : ∀ x y : ℝ, 0 ≤ y → ‖V ((x : ℂ) + y * Complex.I)‖ ≤ majorant y
  re : ∀ y : ℝ, 0 ≤ y → (V ((π : ℂ) + y * Complex.I)).re = 0
  im : ∀ y : ℝ, 0 ≤ y → C * exp (-y) ≤ (V ((π : ℂ) + y * Complex.I)).im

end Krzyz.Abel
