import GradedClocks.Internal.ApertureWideDual

/-! The two selectors arrive once; the later steps preserve both values. -/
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

def machine : E :=
  let input : E := .proj 0
  let g := left (left (left input))
  let d := right (left (left input))
  let q := right (left input)
  let a := right input
  let ops := right q
  chooseZero ops (constant 0) (dispatch g d (left q) (tl ops) (hd ops) a)

def kernel : PR 2 :=
  one (carry (left (left (.proj 0))) machine) (pair (.proj 0) (.proj 1))

theorem carrySpec (g d q a : Nat) :
    test kernel (encode (encode g d) q) a =
      let z := unary machine (encode (encode (encode g d) q) a)
      if z = 0 then 0 else encode (encode g d) (z-1) + 1 := by
  unfold test kernel
  rw [runOne,runPair]
  change unary (carry _ _) (encode (encode (encode g d) q) a) = _
  simp only [carry,zeroEq,constEq,incEq,pairEq,predEq,leftEq,varEq,decoded]

theorem machineMove (g d : Nat) (x : V) (k : List Code.Instr) (op : Code.Instr) (a : Nat) :
    unary machine (encode (encode (encode g d) (state (.run x (op::k)))) a) =
      state (step (clock g d) x k a op) + 1 := by
  let q : E := right (left (.proj 0))
  let s := encode (encode (encode g d) (encode (box x) (stack (op::k)))) a
  have arg : unary (right (.proj 0)) s = a := by simp only [s,clock_code]
  rw [machine]
  simp only [zeroEq,constEq,rightEq,leftEq,varEq,decoded,state,Code.stackCons,
      Nat.succ_ne_zero,ite_false,dispatchEq]
  exact (Code.dispatchExact g d (x := left q)
      (k := tl (right q)) (op := hd (right q))
      (v := x) (ks := k) (o := op) (s := s)
      (by simp only [q,s,clock_code]) (by simp only [q,s,clock_code])
      (by simp only [q,s,clock_code]) (right (.proj 0))) |>.trans (by rw [arg]; rfl)

def transition (g d : Nat) : Code.Transition g d where
  state s := encode (encode g d) (state s)
  code := kernel
  blocked a := by
    rw [carrySpec]
    simp only [machine,clock_code,state,decode]
  done x a := by
    rw [carrySpec]
    simp only [machine,clock_code,state,stack,List.map_nil,pack]
  move x k op a := by
    rw [carrySpec,machineMove]
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]

end Dynamic
end Aperture.Graded.Wide
