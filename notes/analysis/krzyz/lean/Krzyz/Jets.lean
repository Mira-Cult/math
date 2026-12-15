module

public import Krzyz.Choose
public import Krzyz.Log
public import Krzyz.Main
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Finite Taylor data on the disk

A finite jet of the negative logarithm is encoded by a point in a
real convex hull of complex moment vectors. The length of an atomic
representation at this stage may exceed the degree. The first
variation will reduce the support at an extremizer.
-/

open Set MeasureTheory Complex
open Krzyz.Trace
@[expose] public section
noncomputable section
namespace Krzyz.Jet

def dimension (d : ℕ) := Module.finrank ℝ (Fin d → ℂ) + 1

def vector (d : ℕ) (u : ℂ) : Fin d → ℂ := fun i => u ^ ((i : ℕ) + 1)

def hull (d : ℕ) : Set (Fin d → ℂ) :=
  convexHull ℝ (vector d '' {u : ℂ | ‖u‖ = 1})

def moments (p : ℂ → ℂ) (d : ℕ) : Fin d → ℂ :=
  fun i => coeff ((i : ℕ) + 1) p / (2 * ((p 0).re : ℂ))

def direction (t : ℝ) := Complex.exp (-I * t)

def weight (p : ℂ → ℂ) (r t : ℝ) : ℝ :=
  (p (circleMap 0 r t)).re

def Match (d : ℕ) (f g : ℂ → ℂ) : Prop :=
  ∀ j : ℕ, j ≤ d → coeff j f = coeff j g

/-- The same finite dimension works for every admissible function. -/
def AtomicJets : Prop :=
  ∀ (d : ℕ) (f : ℂ → ℂ), Admissible f → f 0 = (‖f 0‖ : ℂ) →
    ∃ k, k ≤ dimension d ∧ ∃ (v : Fin k → ℂ) (m : Fin k → ℝ),
      (∀ i, ‖v i‖ = 1) ∧ (∀ i, 0 < m i) ∧ Match d f (atomFn 1 v m)

end Krzyz.Jet
