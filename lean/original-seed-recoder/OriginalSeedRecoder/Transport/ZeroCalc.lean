import OriginalSeedRecoder.Transport.ZeroLabels
import OriginalSeedRecoder.Transport.ZeroQuote

/-! Smart constructors for the arithmetic fragment. Zero and one code
answer and token respectively, not a signed membership oracle. -/
namespace Aperture.PRA.Finite.Expr
open Bridge Code
open Exec (eqv eqvHit eqvMiss)
variable {M : Type} [Ops M] [Model M]

def op (n : Nat) (x y : M) := machine.smart (tagAt n Z) x y
def sum (x y : M) := op 6 x y
def times (x y : M) := op 7 x y
def sn (x : M) := op 8 x (number Z)
def eqt (x y : M) := rigid (op 9 x y)

theorem opLiterals (n : Nat) (x y : M) :
    op n (number x) (number y) =
    cond (machine.evalLit (tagAt n Z) x y)
      (tree (tagAt n Z) (number x) (number y))
      (number (P (machine.evalLit (tagAt n Z) x y))) := by
  simp only [op,Printer.smart,dataNumber,eqvHit _ _ rfl]

theorem sumNN (x y : M) : sum (number x) (number y) = number (x ⊕ₚ y) := by
  rw [sum,opLiterals,tagAt,evalMachine,ite_eq_left (rfl : 6=6),condS,predS]

theorem timesNN (x y : M) : times (number x) (number y) = number (prodN x y) := by
  rw [times,opLiterals,tagAt,evalMachine,ite_eq_right (by decide : 7 ≠ 6),
    ite_eq_left (rfl : 7=7),condS,predS]

theorem snN (x : M) : sn (number x) = number (S x) := by
  rw [sn,opLiterals,tagAt,evalMachine,ite_eq_right (by decide : 8 ≠ 6),
    ite_eq_right (by decide : 8 ≠ 7),ite_eq_left (rfl : 8=8),condS,predS]

theorem eqtNN (x y : M) : eqt (number x) (number y) = rigid (number (eqv x y O Z)) := by
  rw [eqt,opLiterals,tagAt,evalMachine,ite_eq_right (by decide : 9 ≠ 6),
    ite_eq_right (by decide : 9 ≠ 7),ite_eq_right (by decide : 9 ≠ 8),
    ite_eq_left (rfl : 9=9),condS,predS]

theorem eqtSame (x : M) : eqt (number x) (number x) = token := by
  rw [eqtNN,eqvHit _ _ rfl,token]
theorem eqtDiff {x y : M} (h : x ≠ y) : eqt (number x) (number y) = bot := by
  rw [eqtNN,eqvMiss _ _ h,bot]

theorem plugOp {n : Nat} (h : 1 < n) (x y i a : M) :
    machine.plug (op n x y) i a = op n (machine.plug x i a) (machine.plug y i a) := by
  rw [op,Printer.plugSmart _ (tagGreater (n:=n) (by omega) Z),
    advanceAt (n:=n) (by omega),op]

theorem plugSum (x y i a : M) :
    machine.plug (sum x y) i a = sum (machine.plug x i a) (machine.plug y i a) :=
  plugOp (n:=6) (by decide) _ _ _ _
theorem plugTimes (x y i a : M) :
    machine.plug (times x y) i a = times (machine.plug x i a) (machine.plug y i a) :=
  plugOp (n:=7) (by decide) _ _ _ _
theorem plugSn (x i a : M) :
    machine.plug (sn x) i a = sn (machine.plug x i a) := by
  rw [sn,plugOp (n:=8) (by decide),Printer.plugNum,sn]
theorem plugEqt (x y i a : M) :
    machine.plug (eqt x y) i a = eqt (machine.plug x i a) (machine.plug y i a) := by
  rw [eqt,plugRigid,plugOp (n:=9) (by decide),eqt]

#print axioms eqtNN
end Aperture.PRA.Finite.Expr
