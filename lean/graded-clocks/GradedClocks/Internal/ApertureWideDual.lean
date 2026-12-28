import GradedClocks.Internal.ApertureWideProgram

/-! A genuinely variable grade register, not an enumeration of PR programs.
Wire selection is its only computational use. -/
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

theorem pinTrue (d c z u : E) (s : Nat) :
    unary (makeGuard d (pin c z) (constant 1) u) s =
      frame 9 (encode (unary d s) (encode (unary (pin c z) s) (encode 1 (unary u s))))
        (Code.shifted (Code.pinAt (unary c s) (unary z s)) true (decode (unary u s)).2) := by
  rw [makeGuard,makeEq,Code.shiftExact (Code.pinEq c z s) (b := true) (constEq 1 s)]
  simp only [pairEq,rightEq,constEq]

theorem hitCongr (d c c' x k z r : E) (s : Nat) (e : unary c s = unary c' s) :
    unary (hitCode d c x k z r) s = unary (hitCode d c' x k z r) s := by
  simp only [hitCode,receive,keepPayload,send,zeroEq,ifEq,retEq,protectSpec,
    Code.protectEq,makeEq,consEq,pairEq,pinFrame,pinTrue,Code.pinEq,e]

def wireCode (g : E) (d : E) (x k w z r a : E) :=
  let u := one pred w
  let data := pair z (pair r x)
  let sendHit (j : E) := hitCode d (two remainder j (inc g)) x k z r
  chooseZero a (ret (makeGuard d (gapCode z) (neg r) x) k)
    (chooseZero w (sendHit (one pred a))
      (eqIf a (constant 1) (ret (protect d (make 5 (pair u (pair u data)))) k)
        (eqIf a (constant 2) (ret (protect d (make 6 (pair u data))) k)
          (sendHit (sub a (constant 3))))))

theorem wireSpec (g d x k w z r a : E) (s : Nat) :
    unary (wireCode g d x k w z r a) s =
    unary (Wide.wireCode (unary g s) d x k w z r a) s := by
  have hit (j : E) := hitCongr d (two remainder j (inc g))
      (two remainder j (constant (unary g s+1))) x k z r s (by
        rw [applyTwo,applyTwo,incEq,constEq])
  simp only [wireCode,Wide.wireCode,zeroEq,ifEq,hit]

def dispatch (g : E) (d : E) (x k op a : E) :=
  let t := left op
  let u := right op
  eqIf t (constant 0) (launchCode d x k a)
    (eqIf t (constant 1) (buildCode d x k a (left u) (right u))
    (eqIf t (constant 2) (continueCode d x k u)
    (eqIf t (constant 3) (callCode d x k u)
    (eqIf t (constant 4) (openingCode d x k)
    (eqIf t (constant 5) (openCode d x k)
    (eqIf t (constant 6) (transportCode x k u)
    (eqIf t (constant 7) (wireCode g d x k (left u) (left (right u)) (right (right u)) a)
    (eqIf t (constant 8) (loopCode d x k u)
    (eqIf t (constant 9) (observeCode d x k)
      (askCode d k u a))))))))))

theorem dispatchEq (g d x k op a : E) (s : Nat) :
    unary (dispatch g d x k op a) s =
      unary (Code.dispatch (unary g s) (unary d s) x k op a) s := by
  rw [← Wide.dispatchSpec]
  simp only [dispatch,Wide.dispatch,ifEq,wireSpec]

end Dynamic
end Aperture.Graded.Wide
