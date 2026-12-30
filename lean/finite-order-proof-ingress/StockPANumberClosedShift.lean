import StockPAOldGuardShift

namespace StockPANumberClosedShift
open Z3Source RichGentzen RichGentzen.Signed StockPAOuterShift StockPAZeroShift
open StockPATesterShift StockPANumberProgramShift StockPAOldGuardShift
open StockScopeFieldShift (Aligned alignPos alignNeg freshMatch)
open StockPALeavesSymbolicThree (impF impT rightF leftT testBody invMatrix stepBody)
open StockPALeavesSymbolicSix
local notation "S" => StockScopeFieldShift.shift

theorem transport {n : Nat} (v : E) {C D : Br} (h : Aligned n C D) :
    number C (S n v) = tree n (number D v) := by
  let w := E.p 1 (bound D)
  let z := E.ap w .zero
  let a := E.invariant w
  let b := E.induct w
  let G := E.conj a b
  let m := E.ap w v
  let q := base w
  let p := base (S n w)
  have Q : Pair n p q := baseEq n w
  have C0 := rightFrame (alignNeg h (.arr G m)) G m
  have D0 := alignPos (alignPos (alignPos (alignPos C0 b) a) (stepBody w)) z
  have K := numberProgram n (oldGuard n) v Q (closeTail Q v) D0
  have header : bound C = n+bound D := h
  unfold number
  dsimp only
  rw [freshMatch h 1,header,← invar,← induc,← stepB]
  change Tree.fresh 1 (testBody (S n v)) (n+bound D)
    (impF (S n G) (S n m) (.andT (S n a) (S n b) (.andT (S n z) (S n (stepBody w)) _))) = _
  refine (congrArg (fun t => Tree.fresh 1 (testBody (S n v)) (n+bound D)
    (impF (S n G) (S n m) (.andT (S n a) (S n b) (.andT (S n z) (S n (stepBody w)) t)))) K).trans ?_
  rw [← tst n v]
  rfl

#print axioms transport
end StockPANumberClosedShift
