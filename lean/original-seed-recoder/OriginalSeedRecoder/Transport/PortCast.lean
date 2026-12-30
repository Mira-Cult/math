import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.PortEnv
import OriginalSeedRecoder.Transport.OmegaCardShift

/-! The two new numerical binders each shift the free variables of the open formula, leaving its hole at position zero. The displayed equality is taken from the newest context slot. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
open View (shiftOpened)
namespace ByEquality

def raiseBody (a : M) := machine.shift a O O
def shift2 (a : M) := wk (wk a)
def through (a x y : M) := cvt (shift2 x) (shift2 y) (raiseBody (raiseBody a)) Z
def localG (g a x y : M) :=
  PA.plus (PA.plus g (View.neg (opened a y))) (wk (eqt x y))

theorem wkOpen (a x : M) : wk (opened a x) = opened (raiseBody a) (wk x) :=
  shiftOpened a x Z O

theorem twiceOpen (a x : M) :
    shift2 (opened a x) = opened (raiseBody (raiseBody a)) (shift2 x) := by
  rw [shift2,wkOpen,wkOpen];rfl

theorem lookup (g a x y : M) : At Z (localG g a x y) (eqt (shift2 x) (shift2 y)) := by
  rw [At,inBounds,localG,PA.plus,widthCons,slotZ,PA.wkEq,PA.wkEq]
  exact ⟨leSucc (leZ _),rfl⟩

theorem transportCast {D x y : M} (u : Numeric D x) (w : Numeric D y) (a g : M) :
    Cast (consN O (consN O D)) (localG g a x y)
      (shift2 (opened a x)) (shift2 (opened a y)) (through a x y) := by
  rw [through,cvtIff]
  refine ⟨numericWeak (numericWeak u _) _,numericWeak (numericWeak w _) _,.inl ?_⟩
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr
    ⟨lookup ..,twiceOpen ..,twiceOpen ..⟩))))))

declare_model_quote qRaiseBody for raiseBody [a]

declare_model_quote qShift2 for shift2 [a]

declare_model_quote qThrough for through [a, x, y]

declare_model_quote qLocalG for localG [g, a, x, y]

#print axioms transportCast
end ByEquality
end Aperture.PRA.Finite.Expr.Plain
