import ArithmeticCoding.ProgramIndex
import ArithmeticCoding.FastPairing

namespace Aperture.Graded.PrimitiveDescent.Index
open Aperture.Bridge Aperture.Batch Aperture.KB

/-- Same canonical program index, computed by fast host Cantor
arithmetic rather than repeated diagonal enumeration. -/
def serialFast : {n : Nat} → PR n → Nat
  | _, .zero => encodeFast 0 0
  | _, .succ => encodeFast 1 0
  | _, .proj i => encodeFast 2 i.val
  | _, .comp (m:=m) f xs =>
    encodeFast 3 (encodeFast m (encodeFast (serialFast f) (packFast (List.ofFn fun i => serialFast (xs i)))))
  | _, .recN a b => encodeFast 4 (encodeFast (serialFast a) (serialFast b))

theorem serialFast_eq {n : Nat} (p : PR n) : serialFast p=serial p := by
  induction p with
  | zero => rfl
  | succ => rfl
  | proj i => simp only [serialFast,serial,encodeFast_eq]
  | comp f xs ih hxs =>
    simp only [serialFast,serial,encodeFast_eq,packFast_eq,ih,hxs]
  | recN a b iha ihb => simp only [serialFast,serial,encodeFast_eq,iha,ihb]

#print axioms serialFast_eq
end Aperture.Graded.PrimitiveDescent.Index
