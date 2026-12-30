import PrimitiveDescent.Internal.PRDescentHeight
import PrimitiveDescent.Internal.PRDescentConstruct

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source
open Aperture.Graded.PrimitiveDescent.Syntax

def rank7 (t : E) := add (four t) (add (add t t) t)
def memDepth (t : E) := add (rank7 t) (constant 2)
def eqDepth (t : E) := chooseZero t (constant 2) (rank7 t)
def qDepth (t x : E) := inc (chooseZero t (maximum (constant 3) x) x)

theorem memExact (s : SortTy) : mH s = 7*s.level+2 := by
  induction s with
  | nat => rfl
  | set t h =>
    cases t <;> simp only [mH,qH,SortTy.level] at h ⊢ <;> omega

theorem eqExact (s : SortTy) : eH s = if s.level = 0 then 2 else 7*s.level := by
  cases s with
  | nat => rfl
  | set t =>
    rw [eH,memExact,SortTy.level,ite_eq_right (Nat.succ_ne_zero _)]
    cases t <;> simp only [qH] <;> omega

variable {x t : E} {s : SortTy} {z k : Nat}

@[clock_code] theorem rank7Spec (t : E) (z : Nat) :
    unary (rank7 t) z = 7 * unary t z := by
  simp only [rank7,clock_code,fuel];omega

theorem memDepthSpec (h : unary t z = s.level) : unary (memDepth t) z = mH s := by
  simp only [memDepth,clock_code,h,memExact]
theorem eqDepthSpec (h : unary t z = s.level) : unary (eqDepth t) z = eH s := by
  simp only [eqDepth,clock_code,h,eqExact]
theorem qDepthSpec (h : unary t z = s.level) (b : unary x z = k) :
    unary (qDepth t x) z = qH s k := by
  cases s <;> simp [qDepth,clock_code,h,b,qH,SortTy.level]

#print axioms memExact
#print axioms eqExact

end Aperture.Graded.PrimitiveDescent.Walk