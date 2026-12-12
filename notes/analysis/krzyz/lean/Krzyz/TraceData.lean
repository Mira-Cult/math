module

public import Krzyz.Phase
public import Krzyz.Stationary

/-!
# Real parameter directions in the atomic problem

The node vⱼ is the conjugate of the location, so its angular motion
is vⱼ exp(i t bⱼ) when the location moves by −t bⱼ. The phase
factor ξ is multiplied by exp(i t c). The mass velocity is uⱼ.
-/

open Complex Filter Topology
@[expose] public section
noncomputable section
namespace Krzyz.Trace

variable {N : ℕ}

structure Direction (N : ℕ) where
  c : ℝ
  b : Fin N → ℝ
  u : Fin N → ℝ

def spin (n : ℕ) (N : ℕ) : Direction N where
  c := -(n : ℝ)
  b := fun _ => 1
  u := fun _ => 0

def U (v z : ℂ) : ℂ := -2 * (v * z) / (1 - v * z) ^ 2

def A (n : ℕ) (v : Fin N → ℂ) (m : Fin N → ℝ) (z : ℂ) : ℂ :=
  (∑ j, (m j : ℂ) * U (v j) z) - n

def field (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N) (z : ℂ) : ℂ :=
  (d.c : ℂ) + ∑ j, ((m j : ℂ) * d.b j * U (v j) z + I * d.u j * herglotz (v j) z)

def atomFn (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) (z : ℂ) : ℂ :=
  ξ * exp (-(∑ j, (m j : ℂ) * herglotz (v j) z))

def family (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N)
    (t z : ℂ) : ℂ :=
  ξ * exp (I * t * d.c) * exp (-(∑ j, ((m j : ℂ) + t * d.u j) *
    herglotz (v j * exp (I * t * d.b j)) z))

structure Pair (n : ℕ) (v : Fin N → ℂ) (m : Fin N → ℝ)
    (d e : Direction N) : Prop where
  unit : ∀ j, d.b j ^ 2 + e.b j ^ 2 = 1
  tangent : ∀ j, d.b j * d.u j + e.b j * e.u j = 0
  positive : 0 < ∑ j, (d.u j ^ 2 + e.u j ^ 2)
  square : ∀ᶠ z in 𝓝 (0 : ℂ), field v m d z ^ 2 + field v m e z ^ 2 = A n v m z ^ 2

end Krzyz.Trace
