import PrimitiveDescent.Internal.PRDescentDispatch
import PrimitiveDescent.Internal.PRDescentBare

/-! A uniform generator in the stock PR grammar: no interpreter for arbitrary
    PR programs; both outputs are fixed expressions with two inputs. -/
namespace Aperture.Graded.PrimitiveDescent.Encoded
open Aperture.Bridge
open Aperture.Batch hiding bit
open Aperture.KB hiding legal legalExact
open Aperture.Code (bit E unary one two left right pair hd tl inc pred constant consCode
  chooseZero eqIf neg sub add revStep revMap mapCode iterate loop
  ltIf runOne runPair runTwo runChoose runInc runLt runConstant runIterate constEq
  varEq pairEq leftEq rightEq consEq tlEq hdEq incEq zeroEq ifEq predEq ltEq negEq addEq)
open Aperture.Graded.Code (V frame make makeGuard link box pool readPool
  ret push args block gapCode stack state retEq pushEq makeEq applyTwo
  guardExact gapExact hitExact readExact negBit)

open Aperture.Code (runRevMap loopStep)
variable {g d : Nat}

def capture (b : Raw.Body g d) (q : Raw.Config g d) (w : Word) :=
  encode (seed b) (encode (state (project q)) (pack w))

def init : E := pair (.proj 0) (pair (constant (state Graded.start)) (constant 0))

theorem initSpec (b : Raw.Body g d) :
    unary init (seed b) = capture b Graded.start [] := by
  simp only [init,pairEq,varEq,constEq]
  rfl

/-- Accumulator: (seed, (encoded state, reversed digits)). Behaviour
    after reaching an inactive state is irrelevant to prefix descent. -/
def next : E :=
  let a : E := .proj 0
  let t := left a
  let w := right (right a)
  let q := left (right a)
  let root := right (right t)
  let op := hd (right q)
  let move := dispatch (left t) root (left q) (tl (right q)) op
  pair t (pair (one pred move) (consCode (emit root op) w))

theorem nextSpec (b : Raw.Body g d) (q : Raw.Config g d) (w : Word) (h : active q) :
    unary next (capture b q w) = capture b (tick b q) (digit b q :: w) := by
  cases q with
  | blocked => exact False.elim h
  | run x k =>
    cases k with
    | nil => exact False.elim h
    | cons o k =>
      let z := capture b (.run x (o::k)) w
      let a : E := .proj 0
      let t := left a
      let q := left (right a)
      have hs : unary t z = seed b := by simp only [z,t,a,capture,clock_code]
      have wid : unary (left t) z = d := by rw [leftEq,hs,seed,decoded]
      have hr : unary (right (right t)) z = body b := by rw [rightEq,rightEq,hs,seed,decoded,decoded]
      have hw : unary (right (right a)) z = pack w := by simp only [z,a,capture,clock_code]
      have hx : unary (left q) z = box (erase x) := by
        simp only [z,q,a,capture,project,clock_code,state]
      have hk : unary (tl (right q)) z = stack (k.map instr) := by
        simp only [z,q,a,capture,project,clock_code,state,List.map_cons]
      have ho : unary (hd (right q)) z = Code.instr (instr o) := by
        simp only [z,q,a,capture,project,clock_code,state,List.map_cons]
      have step := dispatchSpec wid hr hx hk ho
      have out := emitSpec hr ho
      unfold next
      rw [pairEq,hs,pairEq,predEq,step,Nat.add_sub_cancel,consEq,out,hw]
      rw [capture,tick,stepMap]
      rfl

theorem many (b : Raw.Body g d) (n : Nat) (q : Raw.Config g d) (w : Word)
    (h : Ready b q n) :
    loop (unary next) n (capture b q w) =
      capture b (after b q n) ((word b q n).reverse ++ w) := by
  induction n generalizing q w with
  | zero => rfl
  | succ n ih =>
    have a : active q := h 0 (Nat.zero_lt_succ _)
    have t : Ready b (tick b q) n := fun j hj => h (j+1) (Nat.succ_lt_succ hj)
    rw [loopStep,nextSpec b _ _ a,ih _ _ t,after,word,List.reverse_cons,List.append_assoc]
    rfl

def reverseDigits : PR 2 :=
  one Aperture.Code.second (one Aperture.Code.second (two (iterate next) (.proj 0) (one init (.proj 1))))

theorem reverseSpec (b : Raw.Body g d) (n : Nat) (h : Ready b Graded.start n) :
    test reverseDigits n (seed b) = pack (word b Graded.start n).reverse := by
  unfold test reverseDigits
  rw [runOne,Aperture.Code.runSecond,runOne,Aperture.Code.runSecond,runTwo,runOne]
  change (decode (decode (test (iterate next) n (unary init (seed b)))).2).2 = _
  rw [runIterate,initSpec,many _ _ _ _ h,List.append_nil,capture,decoded,decoded]

def bareDigits : PR 2 := two (revMap (.proj 0)) (.proj 0) reverseDigits

theorem wordLength (b : Raw.Body g d) (q : Raw.Config g d) (n : Nat) :
    (word b q n).length = n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => rw [word,List.length_cons,ih]

theorem bareSpec (b : Raw.Body g d) (n : Nat) (h : Ready b Graded.start n) :
    test bareDigits n (seed b) = stage b n := by
  unfold test bareDigits
  rw [runTwo]
  change test (revMap (.proj 0)) n (test reverseDigits n (seed b)) = _
  rw [reverseSpec b n h]
  have ht := runRevMap (.proj 0) (word b Graded.start n).reverse
  have e : unary (.proj 0) = id := rfl
  rw [List.length_reverse,wordLength,e,List.map_id,List.reverse_reverse] at ht
  exact ht

def fixed : PR 2 := pair (one Aperture.Code.first (.proj 1)) bareDigits
def allGrades : PR 2 := pair (one Aperture.Code.first (one Aperture.Code.second (.proj 1))) (inc fixed)

theorem fixedSpec (b : Raw.Body g d) (n : Nat) (h : Ready b Graded.start n) :
    test fixed n (seed b) = fixedStage b n := by
  unfold test fixed
  rw [runPair,runOne,Aperture.Code.runFirst]
  change encode (decode (seed b)).1 (test bareDigits n (seed b)) = _
  rw [bareSpec _ _ h,seed,decoded]
  rfl

theorem allSpec (b : Raw.Body g d) (n : Nat) (h : Ready b Graded.start n) :
    test allGrades n (seed b) = staticStage b n := by
  unfold test allGrades
  rw [runPair,runOne,Aperture.Code.runFirst,runOne,Aperture.Code.runSecond,runInc]
  change encode (decode (decode (seed b)).2).1 (test fixed n (seed b)+1) = _
  rw [fixedSpec _ _ h,seed,decoded,decoded]
  rfl

theorem descent (b : Raw.Body g d) (n : Nat) (h : Ready b Graded.start (n+1)) :
    test (Levels.Widths.bare g) (test fixed (n+1) (seed b)) (test fixed n (seed b)) = 1 ∧
    test Wide.literal (test allGrades (n+1) (seed b)) (test allGrades n (seed b)) = 1 := by
  have t : Ready b Graded.start n := fun i hi => h i (Nat.lt_succ_of_lt hi)
  rw [fixedSpec _ _ h,fixedSpec _ _ t,allSpec _ _ h,allSpec _ _ t]
  exact ⟨fixedTick b n h,(finiteTick b n h).2.2⟩

#print axioms fixed
#print axioms allGrades
#print axioms descent
end Aperture.Graded.PrimitiveDescent.Encoded
