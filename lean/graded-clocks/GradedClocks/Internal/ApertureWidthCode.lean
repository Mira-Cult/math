import GradedClocks.Internal.ApertureWideProgram

/-! The literal numerical width comparator needs no semantic ordinal order.
    Declarations moved unchanged from the Omega and WidthOrder modules. -/
namespace Aperture.Levels.Omega
open Bridge Batch

def key (b : Fin 2) : PR 2 := Code.one Code.first (.proj b)

theorem keyCode (i : Fin 2) (xs) : (key i).eval xs = (decode (xs i)).1 := by
  rw [key,Code.runOne,Code.runFirst]; rfl

def along (p : PR 2) (f : PR 1) : PR 2 :=
  Code.two p (Code.one f (.proj 0)) (Code.one f (.proj 1))

theorem alongEval (p : PR 2) (f : PR 1) (y x : Nat) :
    test (along p f) y x = test p (Code.unary f y) (Code.unary f x) := by
  unfold test along
  rw [Code.runTwo,Code.runOne,Code.runOne]; rfl

end Aperture.Levels.Omega

namespace Aperture.Levels.Widths
open Bridge

def fork (p : PR 2) : PR 2 :=
  Code.ltIf (Omega.key 0) (Omega.key 1) (Code.inc .zero)
    (Code.eqIf (Omega.key 0) (Omega.key 1)
      p .zero)

def bare (g : Nat) := fork (Omega.along (Graded.Wide.program g) (Code.inc (.proj 0)))

end Aperture.Levels.Widths
