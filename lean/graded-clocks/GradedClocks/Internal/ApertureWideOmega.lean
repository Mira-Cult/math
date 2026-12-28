import GradedClocks.Internal.ApertureWideDualKernel

/-! One PR term for the increasing sum of positive-grade width boards.
Each grade retains its own invalid-code prefix; there is no final root. -/
namespace Aperture.Graded.Wide
open Aperture.Bridge
open Aperture.Batch hiding bit
open Aperture.KB hiding legal legalExact
open Aperture.Code (E unary one two left right pair hd tl inc pred constant consCode
  chooseZero eqIf neg sub remainder fifth revStep revMap mapCode iterate loop
  liveTest advance compareWords ltIf runOne runPair runTwo runChoose runInc
  runHd runTl runLt runConstant runIterate constEq varEq pairEq leftEq rightEq
  consEq tlEq hdEq incEq zeroEq ifEq predEq)
open Aperture.Graded.Code (V frame make makeGuard link box pool readPool
  prepend ret push guardedCall closureCall tag args block signal pin gapCode liftCode
  transportCode instr stack state retEq pushEq makeEq applyTwo)


namespace Dynamic

def accept (g d t : E) :=
  one liveTest (two (iterate (advance kernel)) t
    (pair t (inc (pair (pair g d) (constant Code.initial)))))

def legal (g t : E) : E :=
  chooseZero t (constant 1) (accept g (hd t) (tl t))

theorem acceptSpec (g d t : E) (s : Nat) :
    unary (accept g d t) s =
      if valid (Graded.cap (unary g s) (unary d s) true) (unpack (unary t s)) then 1 else 0 := by
  have h := Code.legalLoop (transition (unary g s) (unary d s)) (unary t s) (unary t s)
    (Nat.le_refl _) Graded.start
  rw [Code.legalExact _ _ _ (Graded.accessible (clockStops _ _))] at h
  have ext (p x : E) : unary (one p x) s = unary p (unary x s) := runOne _ _ _
  rw [accept,ext,applyTwo,pairEq,incEq,pairEq,pairEq,constEq,runIterate]
  exact h

theorem legalSpec (g t : E) (s : Nat) :
    unary (legal g t) s = unary (legalCode (unary g s)) (unary t s) := by
  simp only [legal,legalCode,zeroEq,constEq,acceptSpec,Wide.acceptSpec,varEq,hdEq,tlEq]

def compare (g y x : E) :=
  let a := legal g
  chooseZero (a y) (chooseZero (a x) (ltIf y x (constant 1) (constant 0)) (constant 1))
    (chooseZero (a x) (constant 0) (two compareWords y x))

theorem compareSpec (g y x : E) (s : Nat) :
    unary (compare g y x) s = test (program (unary g s)) (unary y s) (unary x s) := by
  simp only [compare,zeroEq,legalSpec,Aperture.Code.ltEq,constEq,applyTwo]
  unfold test program
  simp only [runChoose,runOne,runLt,runInc]
  rfl

end Dynamic

def rootlessCore : E :=
  let y := left (.proj 0)
  let x := right (.proj 0)
  ltIf (left y) (left x) (constant 1)
    (eqIf (left y) (left x) (Dynamic.compare (inc (left x)) (right y) (right x)) (constant 0))

def rootless : PR 2 := one rootlessCore (pair (.proj 0) (.proj 1))

theorem rootlessSpec (y x : Nat) :
    test rootless y x =
      if (decode y).1 < (decode x).1 then 1
      else if (decode y).1 = (decode x).1 then
        test (program ((decode x).1+1)) (decode y).2 (decode x).2
      else 0 := by
  unfold test rootless
  rw [runOne,runPair]
  change unary rootlessCore (encode y x) = _
  simp only [rootlessCore,Aperture.Code.ltEq,constEq,ifEq,Dynamic.compareSpec,
    incEq,leftEq,rightEq,varEq,decoded]
  rfl

#print axioms Dynamic.transition
#print axioms Dynamic.legalSpec
#print axioms rootlessSpec

end Aperture.Graded.Wide
