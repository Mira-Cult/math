import GradedClocks.Internal.ApertureTierGrade
import GradedClocks.Internal.ApertureGradedRank

/-! The emitter uses the largest specialization grade of the derivation.
Its untyped rank bound does not assert clean execution. -/
namespace Aperture.Tier.Factor
open Aperture.Pure

variable {g d : Nat}

def cut : (u : Cut) → u.color ≤ g → Graded.Raw.Wire g
  | .blank, _ => .blank
  | .hit c, h => .hit ⟨c,Nat.lt_succ_of_le h⟩
  | .arr u v, h => .arr (cut u (Nat.max_le.mp h).1) (cut v (Nat.max_le.mp h).2)
  | .all u, h => .pair (cut u h)

def erase (r : Nat → Nat) (outside : Nat) :
    (p : P) → p.color ≤ g → Graded.Raw.Prog g
  | .var i, _ => .var (r i)
  | .lam b, h => .bind (erase (liftRen r) (outside+1) b h)
  | .app f a, h => .feed (erase r outside f (Nat.max_le.mp h).1)
      (erase r outside a (Nat.max_le.mp h).2)
  | .z, _ => .var outside
  | .q k, h => .feed (.var outside) (erase r outside k h)
  | .gen _ b, h => .bind (erase r outside b h)
  | .replay b, h => .replay (erase r outside b h)
  | .seal b x, h =>
    .seal (erase r outside b (Nat.max_le.mp h).1) (cut x (Nat.max_le.mp h).2)
  | .skip b, h => erase (r ∘ Nat.succ) outside b h

variable {m : T}

def program (D : Deriv [] m .ground) : Graded.Raw.Prog (used D) :=
  erase id 0 (factor D) (factorColor D)

/-- Program admissibility only checks stencil depth. It is not a
sufficient hypothesis for delivery: see the width-13 regression. -/
theorem raw (D : Deriv [] m .ground) (ok : (program D).width ≤ d) :
    Graded.Stops (Graded.Raw.rules (Graded.Raw.annotate (program D) ok)) Graded.start :=
  Graded.Raw.rawStops _ _

theorem rawCap (D : Deriv [] m .ground) (ok : (program D).width ≤ d) (full : Bool) :
    Tree.Below (Graded.Raw.runTree (program D) ok full) (Graded.cap (used D) d full) :=
  Graded.Raw.upper _ _ _

theorem rawOmega (D : Deriv [] m .ground) (ok : (program D).width ≤ d) (full : Bool) :
    let t := Graded.Raw.runTree (program D) ok full
    Tree.Below t (Graded.capOmega full) ∧ ¬Tree.Below (Graded.capOmega full) t := by
  intro t
  have x := rawCap D ok full
  have y := Graded.capToOmega (used D) d full
  exact ⟨Tree.trans x y.1, fun h => y.2 (Tree.trans h x)⟩

theorem controlGrade : used Capture4.typing = 2 := rfl

end Aperture.Tier.Factor
