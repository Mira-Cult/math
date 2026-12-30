import PrimitiveDescent.Internal.PRDescentInvariant
import PrimitiveDescent.Internal.PRDescentOutline

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source

def iffD (x y : E) := andD (impD x y) (impD y x)
def compD (t x : E) := exD (inc t) (allD t (iffD (memD t) (describe x)))
def extD (t : E) := allD (inc t) (allD (inc t)
   (impD (allD t (iffD (memD t) (memD t))) (eqD (inc t))))
def indD (x : E) :=
  let a := describe x
  impD a (impD (allD (constant 0) (impD a a)) (allD (constant 0) a))
def arithmeticD (x : E) :=
  let a := eqD (constant 0)
  let b := allD (constant 0)
  chooseZero x (b (negD a))
    (eqIf x (constant 1) (b (b (impD a a)))
    (eqIf x (constant 2) (b a)
    (eqIf x (constant 4) (b a) (b (b a)))))

variable {x y t : E} {z : Nat} {a b : Fm} {s : SortTy}
theorem iffDSpec (h : unary x z = desc g a) (k : unary y z = desc g b) :
    unary (iffD x y) z = desc g (.iff a b) :=
  andDSpec (impDSpec h k) (impDSpec k h)

theorem compDSpec (g : Nat) (p : unary t z = s.level) (h : unary x z = form a) :
    unary (compD t x) z = desc g (compFormula s a) := by
  have u : unary (inc t) z = (SortTy.set s).level := by rw [Aperture.Code.incEq,p];rfl
  unfold compD compFormula specFormula
  refine exDSpec u (allDSpec p (iffDSpec (memDSpec g _ _ p) ?_))
  rw [descLift]
  exact describeSpec g h

theorem extDSpec (g : Nat) (p : unary t z = s.level) :
    unary (extD t) z = desc g (extFormula s) := by
  have u : unary (inc t) z = (SortTy.set s).level := by rw [Aperture.Code.incEq,p];rfl
  unfold extD extFormula
  exact allDSpec u (allDSpec u (impDSpec
    (allDSpec p (iffDSpec (memDSpec g _ _ p) (memDSpec g _ _ p))) (eqDSpec g _ _ u)))

theorem indDSpec (g : Nat) (h : unary x z = form a) :
    unary (indD x) z = desc g (indFormula a) := by
  have q := describeSpec g h
  have u : unary (constant 0) z = SortTy.nat.level := Aperture.Code.constEq _ _
  unfold indD indFormula Fm.substSucc
  refine impDSpec ?_ (impDSpec (allDSpec u (impDSpec q ?_)) (allDSpec u q))
  · rw [descSubst]; exact q
  · rw [descSubst,descLift]; exact q

theorem arithmeticDSpec (g : Nat) {a : PAAxiom} (h : unary x z = axiomNo a) :
    unary (arithmeticD x) z = desc g a.formula := by
  have u : unary (constant 0) z = SortTy.nat.level := Aperture.Code.constEq _ _
  cases a <;>
    simp (config := {decide:=true}) only [arithmeticD,h,axiomNo,clock_code,PAAxiom.formula,Fm.eqN]
  · exact allDSpec u (negDSpec (eqDSpec g _ _ u))
  · exact allDSpec u (allDSpec u (impDSpec (eqDSpec g _ _ u) (eqDSpec g _ _ u)))
  · exact allDSpec u (eqDSpec g _ _ u)
  · exact allDSpec u (allDSpec u (eqDSpec g _ _ u))
  · exact allDSpec u (eqDSpec g _ _ u)
  · exact allDSpec u (allDSpec u (eqDSpec g _ _ u))

#print axioms compDSpec
#print axioms arithmeticDSpec

end Aperture.Graded.PrimitiveDescent.Walk