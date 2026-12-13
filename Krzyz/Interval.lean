module

public import Krzyz.Slit
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The square root and interval average in §§5 and 6

In real coordinates the factors for the inside and outside weights
differ by a sign under the square root. The complex function B is
evaluated in the open upper half-plane.
-/

open Set MeasureTheory
@[expose] public section
noncomputable section
namespace Krzyz.Average

def W (l r x : ℝ) := Real.sqrt ((x - l) * (r - x))

def S (l r t : ℝ) := Real.sqrt ((t - l) * (t - r))

def outside (l r : ℝ) := Iio l ∪ Ioi r

def density (l r x t : ℝ) := W l r x / (Real.pi * |x - t| * S l r t)

def H (l r : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ∈ Ioo l r then ∫ t in outside l r, density l r x t * F t else F x

def B (l r : ℝ) (z : ℂ) : ℂ :=
  (z - l) ^ (1 / 2 : ℂ) * (z - r) ^ (1 / 2 : ℂ)

def traceB (l r t : ℝ) : ℂ :=
  if t < l then -(S l r t : ℂ)
  else if r < t then (S l r t : ℂ) else (W l r t : ℂ) * Complex.I

end Krzyz.Average
