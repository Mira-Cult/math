import GradedClocks.Internal.ApertureWideStep

/-! A state of the new kernel is (d,q), where q is the same unmodified
state as in the fixed checker. Zero is the absence of an edge only at
the *transition result*: an edge reaching the blocked state is real. -/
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


def machine (g : Nat) : E :=
  let input : E := .proj 0
  let d := left (left input)
  let q := right (left input)
  let a := right input
  let ops := right q
  chooseZero ops (constant 0) (dispatch g d (left q) (tl ops) (hd ops) a)

def carry (d y : E) :=
  chooseZero y (constant 0) (inc (pair d (one pred y)))

def kernel (g : Nat) : PR 2 :=
  one (carry (left (left (.proj 0))) (machine g)) (pair (.proj 0) (.proj 1))

theorem carrySpec (g d q a : Nat) :
    test (kernel g) (encode d q) a =
      let z := unary (machine g) (encode (encode d q) a)
      if z = 0 then 0 else encode d (z-1) + 1 := by
  unfold test kernel
  rw [runOne,runPair]
  change unary (carry _ _) (encode (encode d q) a) = _
  simp only [carry,zeroEq,constEq,incEq,pairEq,predEq,leftEq,varEq,decoded]

theorem machineMove (g d : Nat) (x : V) (k : List Code.Instr) (op : Code.Instr) (a : Nat) :
    unary (machine g) (encode (encode d (state (.run x (op::k)))) a) =
      state (step (clock g d) x k a op) + 1 := by
  let q : E := right (left (.proj 0))
  let s := encode (encode d (encode (box x) (stack (op::k)))) a
  have arg : unary (right (.proj 0)) s = a := by simp only [s,clock_code]
  rw [machine]
  simp only [zeroEq,constEq,rightEq,leftEq,varEq,decoded,state,Code.stackCons,
      Nat.succ_ne_zero,ite_false,dispatchSpec]
  exact (Code.dispatchExact g d (x := left q)
      (k := tl (right q)) (op := hd (right q))
      (v := x) (ks := k) (o := op) (s := s)
      (by simp only [q,s,clock_code]) (by simp only [q,s,clock_code])
      (by simp only [q,s,clock_code]) (right (.proj 0))) |>.trans (by rw [arg]; rfl)

def transition (g d : Nat) : Code.Transition g d where
  state s := encode d (state s)
  code := kernel g
  blocked a := by
    rw [carrySpec]
    simp only [machine,clock_code,state,decode]
  done x a := by
    rw [carrySpec]
    simp only [machine,clock_code,state,stack,List.map_nil,pack]
  move x k op a := by
    rw [carrySpec,machineMove]
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]

end Aperture.Graded.Wide
