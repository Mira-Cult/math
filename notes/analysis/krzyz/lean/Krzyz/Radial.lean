module

public import Krzyz.AbelData

/-!
# The radial variables for the model phase

The variable q is in the closed upper half-plane. Translation by
−i log t with 0 < t ≤ 1 contracts exp(iq) by the factor t.
-/

open Set Complex
@[expose] public section
noncomputable section
namespace Krzyz.Abel

def z (q : ℂ) : ℂ := Complex.exp (I * q)

def w (X : ℂ → ℂ) (q : ℂ) : ℂ := z (X q)

def V (X : ℂ → ℂ) (q : ℂ) : ℂ :=
  Complex.sin (X q) - I * (Real.exp 1 : ℂ) * Complex.cos q - I

def v (X : ℂ → ℂ) (q : ℂ) : ℂ := I * V X q

def radial (q : ℂ) (t : ℝ) : ℂ := q - Real.log t * I

def T (u : ℝ) : ℝ := u * Real.exp ((1 - u) / (1 + u))

def U (X : ℂ → ℂ) (r : ℝ) : ℝ :=
  if r = 0 then 0 else ‖w X (radial (Real.pi : ℂ) r)‖

def quotient (u : ℝ) : ℝ := Real.exp ((u - 1) / (1 + u))

/-- The values of X on the boundary are included in these identities. -/
structure ModelInverse (X : ℂ → ℂ) : Prop where
  primary : Phase.IsPrimary Profile.atoms 1 X
  cont : ContinuousOn X (closure Slit.upper)
  height : ∀ q : ℂ, 0 ≤ q.im → 0 ≤ (X q).im
  value : ∀ q : ℂ, 0 ≤ q.im → Phase.Q Profile.atoms 1 (X q) = q
  regular : ∀ q : ℂ, 0 ≤ q.im → Phase.RegularAt Profile.atoms 1 (X q)
  pi : X (Real.pi : ℂ) = (Real.pi : ℂ)
  arc : ∀ t ∈ Icc (0 : ℝ) Real.pi, (X t).re ∈ Icc 0 Real.pi

end Krzyz.Abel
