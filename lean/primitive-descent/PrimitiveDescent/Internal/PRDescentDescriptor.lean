import PrimitiveDescent.Internal.PRDescentClosed
import PrimitiveDescent.Internal.PRDescentDepth

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source
open Aperture.Graded.PrimitiveDescent.Syntax (depth)
open Aperture.Code (pairEq leftEq rightEq constEq)
variable {x y : E} {z : Nat} {s : SortTy} {a b : Fm}

theorem stableWitness (g : Nat) (a : Fm) :
    ∃ x, Closed (g:=g) x 0 (Source.stability a) := by
  induction a with
  | bot => exact ⟨sR,sRSpec g 0⟩
  | eq s x y => exact ⟨sEq (constant s.level),sEqSpec g (s:=s) (constEq _ _)⟩
  | mem s x y => exact ⟨sMem (constant s.level),sMemSpec g (s:=s) (constEq _ _)⟩
  | neg | and | ex => exact ⟨sNeg,sNegSpec g 0⟩
  | or => exact ⟨sArr sNeg,sArrSpec (sNegSpec g 0)⟩
  | imp _ _ _ ih =>
    obtain ⟨x,h⟩ := ih
    exact ⟨sArr x,sArrSpec h⟩
  | all s _ ih =>
    obtain ⟨x,h⟩ := ih
    exact ⟨sAll (constant s.level) x,sAllSpec (s:=s) (constEq _ _) h⟩

/-- Everything about a premise formula that is used by the compiler. -/
def desc (g : Nat) (a : Fm) :=
  encode (depth a) (prog (Source.stability (g:=g) a 0))

theorem stableClosed (h : unary x z = desc g a) :
    Closed (g:=g) (right x) z (Source.stability a) := by
  obtain ⟨q,e⟩ := stableWitness g a
  intro l
  rw [rightEq,h,desc,decoded]
  exact (e 0).symm.trans (e l)

theorem depthOf (h : unary x z = desc g a) :
    unary (left x) z = depth a := by rw [leftEq,h,desc,decoded]

theorem pairDesc (d : unary x z = depth a) (s : Closed (g:=g) y z (Source.stability a)) :
    unary (pair x y) z = desc g a := by rw [pairEq,d,s 0];rfl

def botD := pair (constant 0) sR
def eqD (t : E) := pair (eqDepth t) (sEq t)
def memD (t : E) := pair (memDepth t) (sMem t)
def negD (x : E) := pair (inc (left x)) sNeg
def impD (x y : E) := pair (inc (maximum (left x) (left y))) (sArr (right y))
def andD (x y : E) := pair (inc (inc (maximum (left x) (inc (left y))))) sNeg
def orD (x y : E) :=
  pair (inc (maximum (inc (left x)) (inc (inc (left y))))) (sArr sNeg)
def allD (t x : E) := pair (qDepth t (left x)) (sAll t (right x))
def exD (t x : E) := pair (inc (qDepth t (inc (left x)))) sNeg

theorem botDSpec (g z : Nat) : unary botD z = desc g .bot :=
  pairDesc (a:=.bot) (constEq 0 z) (sRSpec g z)

theorem eqDSpec (g : Nat) (v w : Tm) (h : unary x z = s.level) :
    unary (eqD x) z = desc g (.eq s v w) :=
  pairDesc (a:=.eq s v w) (eqDepthSpec h) (sEqSpec g h)

theorem memDSpec (g : Nat) (v w : Tm) (h : unary x z = s.level) :
    unary (memD x) z = desc g (.mem s v w) :=
  pairDesc (a:=.mem s v w) (memDepthSpec h) (sMemSpec g h)

theorem negDSpec (h : unary x z = desc g a) : unary (negD x) z = desc g (.neg a) :=
  pairDesc (a:=.neg a) (by rw [depth,Aperture.Code.incEq,depthOf h]) (sNegSpec g z)

theorem impDSpec (h : unary x z = desc g a) (k : unary y z = desc g b) :
    unary (impD x y) z = desc g (.imp a b) :=
  pairDesc (a:=.imp a b) (by simp only [depth,clock_code,depthOf h,depthOf k])
    (sArrSpec (stableClosed k))

theorem andDSpec (h : unary x z = desc g a) (k : unary y z = desc g b) :
    unary (andD x y) z = desc g (.and a b) :=
  pairDesc (a:=.and a b) (by simp only [depth,clock_code,depthOf h,depthOf k]) (sNegSpec g z)

theorem orDSpec (h : unary x z = desc g a) (k : unary y z = desc g b) :
    unary (orD x y) z = desc g (.or a b) :=
  pairDesc (a:=.or a b) (by simp only [depth,clock_code,depthOf h,depthOf k])
    (sArrSpec (sNegSpec g z))

theorem allDSpec (h : unary x z = s.level) (k : unary y z = desc g a) :
    unary (allD x y) z = desc g (.all s a) :=
  pairDesc (a:=.all s a) (qDepthSpec h (depthOf k)) (sAllSpec h (stableClosed k))

theorem exDSpec (h : unary x z = s.level) (k : unary y z = desc g a) :
    unary (exD x y) z = desc g (.ex s a) :=
  pairDesc (a:=.ex s a) (by
    rw [depth,Aperture.Code.incEq,qDepthSpec h (show unary (inc (left y)) z = depth a+1 by
      rw [Aperture.Code.incEq,depthOf k])]) (sNegSpec g z)

#print axioms stableClosed

end Aperture.Graded.PrimitiveDescent.Walk