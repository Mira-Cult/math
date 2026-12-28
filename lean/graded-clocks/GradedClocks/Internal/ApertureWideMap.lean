import GradedClocks.Internal.ApertureGradedRecognizer

/-! One width register for an entire block. The only inner loop that
needs this register is movement of a captured pool. It carries the same
width at every slot, before reversing back into the original order. -/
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


def protect (d f : E) :=
  makeGuard d (constant (link (.shift 0))) (constant 0) f

theorem protectSpec (d f : E) (s : Nat) :
    unary (protect d f) s = unary (Code.protect (unary d s) f) s := by
  simp only [protect,Code.protect,makeGuard,makeEq,pairEq,constEq]

def slot (d f : E) :=
  makeGuard d (constant (link (.shift 1))) (constant 0) f

theorem slotSpec (d f : E) (s : Nat) :
    unary (slot d f) s = unary (Code.moveSlot (unary d s)) (unary f s) := by
  have theShift (x : E) (t : Nat) := Code.shiftExact (constEq (link (.shift 1)) t)
    (b := false) (constEq 0 t) (right x)
  simp only [slot,Code.moveSlot,makeGuard,makeEq,pairEq,constEq,theShift,rightEq,varEq]

def drag : E :=
  let d := left (.proj 0)
  let q := right (.proj 0)
  let w := left q
  pair d (pair (tl w) (consCode (slot d (hd w)) (right q)))

theorem dragSpec (d q : Nat) :
    unary drag (encode d q) = encode d (unary (revStep (Code.moveSlot d)) q) := by
  have rev (p : E) : unary (revStep p) q =
      encode (decode ((decode q).1-1)).2
      (encode (unary p (decode ((decode q).1-1)).1) (decode q).2 + 1) := by
    unfold unary revStep
    simp only [runPair,runTl,runInc,runOne,runHd,Aperture.Code.runFirst,Aperture.Code.runSecond]
    rfl
  simp only [drag,pairEq,consEq,tlEq,slotSpec,hdEq,leftEq,rightEq,varEq,decoded,rev]

theorem dragMany (n d q : Nat) :
    loop (unary drag) n (encode d q) =
      encode d (loop (unary (revStep (Code.moveSlot d))) n q) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loop,ih,dragSpec,loop]

def movePool (d l : E) :=
  let n := left l
  let acc := pair (right l) (constant 0)
  let body := two (iterate drag) n (pair d acc)
  pair n (two (revMap (.proj 0)) n (right (right body)))

theorem rawMap (n w d : Nat) :
    test (mapCode (Code.moveSlot d)) n w =
    test (revMap (.proj 0)) n
      (decode (loop (unary (revStep (Code.moveSlot d))) n (encode w 0))).2 := by
  unfold test mapCode
  rw [runTwo,runTwo]
  change test (revMap (.proj 0)) n (test (revMap (Code.moveSlot d)) n w) = _
  have h (p : E) : test (revMap p) n w =
      (decode (loop (unary (revStep p)) n (encode w 0))).2 := by
    unfold test revMap
    rw [runOne,Aperture.Code.runSecond,runTwo,runPair,runIterate]
    rfl
  rw [h]; rfl

theorem moveSpec (d l : E) (s : Nat) :
    unary (movePool d l) s = unary (Code.movePool (unary d s) l) s := by
  simp only [movePool,Code.movePool,pairEq,applyTwo,rightEq,runIterate,constEq,dragMany,decoded,rawMap]

end Aperture.Graded.Wide
