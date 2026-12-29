import FiniteOrderAnalysis.Internal.ApertureDiagramMapped

/-! Literal equations of the unary PR expression language. The input is an arbitrary diagram number. -/
namespace Aperture.Names.Mixed.Numerics.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

def ifZero (x y z : Q B) := if x=0 then y else z
def ifEq (x y u v : Q B) := if x=y then u else v
def ifLt (x y u v : Q B) := if x<y then u else v
def sum (x y : Q B) := x+y
def diff (x y : Q B) := x-y

variable (x y u v : Code.E) (s : Q B)

theorem ap_zero : one (Code.chooseZero x y u) s = ifZero (one x s) (one y s) (one u s) :=
  choose x y u _
theorem ap_eq : one (Code.eqIf x y u v) s = ifEq (one x s) (one y s) (one u s) (one v s) :=
  eqIf x y u v _
theorem ap_lt : one (Code.ltIf x y u v) s = ifLt (one x s) (one y s) (one u s) (one v s) :=
  ltIf x y u v _
theorem ap_pair : one (Code.pair x y) s = encode (one x s) (one y s) := evPair x y _
theorem ap_add : one (Code.add x y) s = sum (one x s) (one y s) := evAdd x y _
theorem ap_sub : one (Code.sub x y) s = diff (one x s) (one y s) := evSub x y _
theorem ap_inc : one (Code.inc x) s = S (one x s) := evInc x _
theorem ap_const (j : Nat) : one (Code.constant j) s = numeral B j := evConst j _
theorem ap_one (p : PR 1) : one (Code.one p x) s = one p (one x s) := evOne p x _
theorem ap_two (p : PR 2) : one (Code.two p x y) s = two p (one x s) (one y s) := evTwo p x y _
theorem ap_hd : one (Code.hd x) s = head (one x s) := evHd x _
theorem ap_tl : one (Code.tl x) s = tail (one x s) := evTl x _
theorem ap_left : one (Code.left x) s = first (one x s) := ap_one x s _
theorem ap_right : one (Code.right x) s = second (one x s) := ap_one x s _
theorem ap_cons : one (Code.consCode x y) s = push (one x s) (one y s) := by
  rw [Code.consCode,ap_inc,ap_pair,push]
theorem ap_entry : one (Code.entry x y) s = item (one x s) (one y s) := by
  rw [Code.entry,Code.nth,ap_hd,ap_two]; rfl
theorem ap_block : one Code.block s = numeral B 1 := ap_const s _

end
end Aperture.Names.Mixed.Numerics.Machine
