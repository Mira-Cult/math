import GradedClocks.Internal.ApertureGradedRecognizer

/-! Exact all-legal arrow-only subrule. At positive build allowance
digits 3 and 4 modulo 5 block (out-of-range pick). Other physical
moves, the numerical replies, and the actual state coding are
unchanged. This is not a selected-script policy. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.Graded.ArrowFloor
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Tree Aperture.Descent
open Aperture.Graded.Code
open Aperture.Code hiding base flags link liftCode liftExact gapCode gapExact testFlag lookup
  liftedLookup lookupExact getCode getExact Transition legalLoop legalCode legalCodeExact

def disabled (op : Op Nat Nat) (a : Nat) : Bool :=
  match op with
  | .build p _ => p != 0 && decide (3≤a%5)
  | _ => false

def arrowClock (d : Nat) : Rules Nat Nat :=
  { clock 0 d with
    select := fun p l a => if p != 0 && decide (3≤a%5) then .pick l else
      (clock 0 d).select p l a }

theorem stepEq (d : Nat) (x : Box Nat Nat) (k : List (Op Nat Nat)) (a : Nat)
    (op : Op Nat Nat) :
    step (arrowClock d) x k a op =
      if disabled op a then .blocked else step (clock 0 d) x k a op := by
  cases op <;> try rfl
  case build p l =>
    simp only [step,disabled,arrowClock]
    by_cases h : (p != 0 && decide (3≤a%5))=true
    · simp [h,pick]
    · simp [h]
  case loop n f => cases n <;> rfl

theorem stopsFrom {d : Nat} {s : State Nat Nat} (h : Stops (clock 0 d) s) :
    Stops (arrowClock d) s := by
  induction h with
  | blocked=>exact .blocked
  | done x=>exact .done x
  | @next x k op all ih =>
    apply Stops.next
    intro a
    rw [stepEq]
    split
    · exact .blocked
    · exact ih a

noncomputable def cap (d : Nat) (full : Bool) : Tree Nat :=
  branch (fun op=>full || prompt op) start (accessible (stopsFrom (clockStops 0 d)))

def legal (d : Nat) : State Nat Nat→Word→Bool
  | _,[]=>true
  | .blocked,_::_ | .run _ [],_::_=>false
  | .run x (op::k),a::w=>legal d (step (arrowClock d) x k a op) w

theorem legalExact (d : Nat) (s : State Nat Nat) (acc : Acc (Edge (arrowClock d)) s) (w : Word) :
    legal d s w = valid (branch (fun _=>true) s acc) w := by
  induction w generalizing s with
  | nil => simp [legal,valid]
  | cons a w ih =>
    cases s with
    | blocked=>cases acc; rfl
    | run x k=>
      cases k with
      | nil=>cases acc; rfl
      | cons op k=>rw [unfoldBranch]; exact ih _ _

def disabledCode (op a : E) : E :=
  eqIf (left op) (constant 1)
    (chooseZero (left (right op)) (constant 0)
      (ltIf (two remainder a (constant 5)) (constant 3) (constant 0) (constant 1)))
    (constant 0)

theorem disabledCodeExact (op : E) (a : E) (o : Op Nat Nat) (s : Nat) (e : unary op s=instr o) :
    unary (disabledCode op a) s = if disabled o (unary a s) then 1 else 0 := by
  cases o <;> simp (config := { decide := true }) only [disabledCode,disabled,ifEq,leftEq,rightEq,e,instr,decoded,constEq,
    ite_true,ite_false,zeroEq,applyTwo,runRem,Aperture.Code.ltEq]
  rename_i p l
  cases p with
  | zero=>rfl
  | succ p=>
    by_cases h : 3≤unary a s % 5
    · simp [h,Nat.not_lt.mpr h]
    · simp [h,Nat.lt_of_not_ge h]

def machine (d : Nat) : PR 1 :=
  let input : E:=.proj 0
  let q:=left input
  let a:=right input
  let ops:=right q
  chooseZero ops (constant 0)
    (chooseZero (disabledCode (hd ops) a)
      (dispatch 0 d (left q) (tl ops) (hd ops) a) (constant 1))

def transition (d : Nat) : PR 2 := one (machine d) (pair (.proj 0) (.proj 1))

theorem transitionPair (d q a : Nat) :
    test (transition d) q a=unary (machine d) (encode q a) := by
  unfold transition test
  rw [runOne,runPair]
  rfl

theorem blockedExact (d a : Nat) : test (transition d) (state .blocked) a=0 := by
  rw [transitionPair,machine]
  simp only [clock_code,state,decode]

theorem doneExact (d : Nat) (x : Box Nat Nat) (a : Nat) :
    test (transition d) (state (.run x [])) a=0 := by
  rw [transitionPair,machine]
  simp only [clock_code,state,stack,List.map_nil,pack]

theorem moveExact (d : Nat) (x : Box Nat Nat) (k : List (Op Nat Nat)) (op : Op Nat Nat) (a : Nat) :
    test (transition d) (state (.run x (op::k))) a=
      state (step (arrowClock d) x k a op)+1 := by
  rw [transitionPair,machine]
  simp only [zeroEq,constEq,rightEq,leftEq,varEq,decoded,state,stackCons,Nat.succ_ne_zero,ite_false]
  let s:=encode (encode (box x) (stack (op::k))) a
  let x' := left (left (.proj 0))
  let k' := tl (right (left (.proj 0)))
  let op' := hd (right (left (.proj 0)))
  let a' := right (.proj 0)
  have ho : unary op' s=instr op := by simp only [op',s,clock_code]
  have harg : unary a' s=a := by simp only [a',s,clock_code]
  have hex := disabledCodeExact op' a' op s ho
  have move := dispatchExact 0 d (x:=x') (k:=k') (op:=op') (v:=x) (ks:=k) (o:=op) (s:=s)
    (by simp only [x',s,clock_code]) (by simp only [k',s,clock_code]) ho a'
  change (if unary (disabledCode op' a') s=0 then unary (dispatch 0 d x' k' op' a') s else 1) = _
  rw [hex,move,harg,stepEq]
  cases h : disabled op a <;> simp [state]

theorem legalLoop (d i w : Nat) (h : w≤i) (s : State Nat Nat) :
    unary liveTest (loop (unary (advance (transition d))) i (encode w (state s+1))) =
      if legal d s (unpack w) then 1 else 0 := by
  induction i generalizing w s with
  | zero =>
    have : w=0:=by omega
    simp [this,loop,livePair,unpack,legal]
  | succ i ih =>
    cases w with
    | zero=>
      have e : unary (advance (transition d)) (encode 0 (state s+1))=encode 0 (state s+1) := by simp [runAdvance]
      rw [frozen e]
      simp [livePair,unpack,legal]
    | succ w=>
      rw [loopStep,runAdvance,unpack]
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
      cases s with
      | blocked=>rw [blockedExact,failed]; rfl
      | run x k=>
        cases k with
        | nil=>rw [doneExact,failed]; rfl
        | cons op k=>rw [moveExact,legal]; exact ih _ (by have:=small w; omega) _

def legalCode (d : Nat) : PR 1 :=
  one liveTest (two (iterate (advance (transition d))) (.proj 0)
    (pair (.proj 0) (constant (state Graded.start+1))))

theorem legalCodeExact (d w : Nat) :
    unary (legalCode d) w=if legal d Graded.start (unpack w) then 1 else 0 := by
  unfold unary legalCode
  rw [runOne,runTwo,runPair,runConstant,runIterate]
  exact legalLoop d w w (Nat.le_refl _) Graded.start

def program (d : Nat) : PR 2 :=
  let y : PR 2 := .proj 0
  let x : PR 2 := .proj 1
  let a := one (legalCode d)
  chooseZero (a y) (chooseZero (a x) (ltIf y x (inc .zero) .zero) (inc .zero))
    (chooseZero (a x) .zero compareWords)

noncomputable def historyOrder (d : Nat) := KB.order (cap d true)

theorem decides (d y x : Nat) : test (program d) y x =
    if (historyOrder d).lt y x then 1 else 0 := by
  unfold test program
  simp only [runChoose,runOne,legalCodeExact,runLt,runInc]
  change (if (if legal d Graded.start (unpack y) then 1 else 0 : Nat) = 0 then
    (if (if legal d Graded.start (unpack x) then 1 else 0 : Nat) = 0 then
      (if y < x then 1 else 0) else 1) else
    (if (if legal d Graded.start (unpack x) then 1 else 0 : Nat) = 0 then 0
      else test compareWords y x)) =
    if earlier (cap d true) y x then 1 else 0
  rw [compareExact]
  have e (w : Word) : legal d Graded.start w = valid (cap d true) w :=
    legalExact d Graded.start (accessible (stopsFrom (clockStops 0 d))) w
  rw [e,e]
  cases hy : valid (cap d true) (unpack y) <;>
    cases hx : valid (cap d true) (unpack x) <;> simp [earlier,hx,hy]

#print axioms stepEq
#print axioms stopsFrom
#print axioms moveExact
#print axioms legalCodeExact
#print axioms decides
end Aperture.Graded.ArrowFloor
