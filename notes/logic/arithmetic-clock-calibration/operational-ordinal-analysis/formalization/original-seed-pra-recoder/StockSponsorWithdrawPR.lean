import StockSponsorSubstitute

/-!
**Search terms** · primitive recursive Bill evaluator | numeric next |
bounded filling | withdrawal prefix | no evaluator fuel assumption

Words for none and the empty Bill are distinguished even when a query
or an application immediately exhausts all local work.
-/

set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Number
open Aperture.Bridge Aperture.Code Aperture.Batch
open StockIndexedUnifiedPRScaffold
open StockIndexedUnifiedPRPaint (pushPR runPush)
open StockIndexedUnifiedPRPaintThin (constant constantExact node2 node2Exact node3 node3Exact)
open StockIndexedUnifiedPRArithmetic (field fieldRun inspectWord inspectNode inspectVec
  matchTag matchTagRun valueRun unaryExact)
open StockIndexedUnifiedPRSourceArena (vecInjective nodeEq)
open StockIndexedUnifiedPRTable (triLower)
open StockIndexedUnifiedPRRawRoles (lenPR lenExact)
open StockIndexedSourcePRSubst (four runFour)
open StockIndexedUnifiedPRArithmetic renaming unary → node1
open StockIndexedUnifiedPRTableAt (three run3 runThree)

variable {m : Nat}


theorem To.finish {a n x : Nat} {d : List Nat} (w : To a (state [] d) n) (le : n ≤ x) :
    test (iteratePR tick) x a = state [] d := by
  obtain ⟨k,h,e⟩ := w
  rw [runIteratePR,← Nat.add_sub_of_le (show k ≤ x by omega)]
  generalize x-k = i
  induction i with
  | zero => exact e
  | succ i ih => exact (congrArg (unary tick) ih).trans (freeze d)

def fillPR : PR 2 :=
  let x := PR.proj 0
  let g := PR.proj 1
  let init := pair (pushPR (node2 0 x g) .zero) .zero
  let out := two (iteratePR tick) (Aperture.Code.add x x) init
  field (one Aperture.Code.second out) 0

theorem fill_run (x g : Nat) : test fillPR x g =
    inspectWord (decode (test (iteratePR tick) (2*x) (state [job x g] []))).2 0 := by
  unfold test fillPR
  rw [fieldRun,runOne,runSecond,runTwo,runAdd,runPair,cons_run,node2Exact,Nat.two_mul]
  rfl

theorem fill_exact {x : Nat} {g : Store} {y : Nat} (w : Sub x g [] [] y) :
    test fillPR x (store g) = y := by
  rw [fill_run,To.finish w (Nat.le_refl _),state,decoded,inspectVec]
  rfl

theorem arg_exact (x : Arg) (g : Store) :
    test fillPR (arg x) (store g) = value (x.fill g) :=
  fill_exact (arg_sub x g [] [])

theorem plan_exact (p : Plan) (g : Store) :
    test fillPR (plan p) (store g) = bill (p.fill g) :=
  fill_exact (plan_sub p g [] [])

/-- Total on all integers. The specification covers every Bill, including
stuck applications and self-application. -/
def nextPR : PR 1 :=
  let w := PR.proj 0
  let f := field w 1
  let x := field w 2
  let choice := chooseZero f x (field w 3)
  let call := two fillPR (field f 1) (pushPR x (field f 2))
  matchTag w 1 (inc f)
    (matchTag w 2 (inc choice)
      (matchTag w 3 (matchTag f 2 (inc call) .zero) .zero))

theorem next_run (w : Nat) : unary nextPR w =
    let f := inspectWord w 1
    let x := inspectWord w 2
    if inspectWord w 0 = 1 then f+1
    else if inspectWord w 0 = 2 then (if f = 0 then x else inspectWord w 3)+1
    else if inspectWord w 0 = 3 then
      if inspectWord f 0 = 2 then test fillPR (inspectWord f 1) (add x (inspectWord f 2))+1
      else 0
    else 0 := by
  unfold unary nextPR
  simp only [matchTagRun,runInc,fieldRun,runChoose,runTwo,cons_run,PR.eval]
  rfl

theorem inspect_zero (i : Nat) : inspectWord 0 i = 0 := by
  rw [show 0 = vec [] from rfl,inspectVec]
  simp [vec]

theorem next_exact (b : Bill) :
    unary nextPR (bill b) = optionBill b.next? := by
  rw [next_run]
  cases b with
  | zero => simp [bill,inspect_zero,optionBill,Bill.next?]
  | cap => simp [bill,inspectNode,optionBill,Bill.next?]
  | both r => cases r <;> simp [bill,inspectNode,optionBill,Bill.next?]
  | apply f x =>
    cases f with
    | unit => simp [bill,value,inspectNode,inspect_zero,optionBill,Bill.next?]
    | pair => simp [bill,value,inspectNode,optionBill,Bill.next?]
    | fn p g =>
      simp [bill,value,inspectNode,optionBill,Bill.next?]
      exact plan_exact p (x::g)

def nextOptPR : PR 1 :=
  chooseZero (.proj 0) .zero (one nextPR (one pred (.proj 0)))

theorem next_opt (b : Option Bill) :
    unary nextOptPR (optionBill b) = optionBill (b.bind Bill.next?) := by
  unfold unary nextOptPR
  rw [runChoose]
  cases b with
  | none => rfl
  | some b =>
    change (if bill b+1 = 0 then _ else _) = _
    rw [ite_eq_right (Nat.succ_ne_zero _),runOne,runOne,runPred]
    change unary nextPR (bill b+1-1) = _
    rw [Nat.add_sub_cancel,next_exact]
    rfl

def withdrawPR : PR 2 :=
  two (iteratePR nextOptPR) (.proj 0) (inc (.proj 1))

theorem withdraw_walk (n : Nat) (o : Option Bill) :
    walk (unary nextOptPR) (optionBill o) n = optionBill (o.bind (withdraw n)) := by
  induction n generalizing o with
  | zero => cases o <;> rfl
  | succ n ih =>
    rw [← walkAfterFirst,next_opt,ih]
    cases o <;> rfl

theorem withdraw_exact (n : Nat) (b : Bill) :
    test withdrawPR n (bill b) = optionBill (withdraw n b) := by
  unfold test withdrawPR
  rw [runTwo,runIteratePR]
  exact withdraw_walk n (some b)

#print axioms plan_exact
#print axioms next_exact
#print axioms withdraw_exact

end StockSponsor.Number
