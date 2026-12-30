import StockSponsorChargePR

/-!
**Search terms** · primitive recursive descent sequence | static Plan word |
unit payments | actual cursor marks | numerical Zω | orbit transformer

The input to the unconditional numeric engine is the *open* budget and
its initial seats. A separate interface recovers the exact Mark at each
command boundary from a PR implementation of the original machine.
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
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)
open StockIndexedCutTree (Frame)
open StockLazyUnifiedFront (Code SelectedReached ClosedBadStep)
open StockLazyUnifiedCommand (Cmd)
open StockIndexedUnifiedFiniteWords (ArenaWords commandWord cellWord lineWord kontWord)
open StockIndexedUnifiedPRRawDebt (debtPR debtExact)
open StockIndexedUnifiedPRRawPlay (preludePR preludeExact headsWord)
open StockIndexedUnifiedBadPrefix (Cursor)
open StockIndexedUnifiedDeterministic (iterate)
open StockLazyUnifiedPlay

variable {k : Nat} {R : Root} {C F : Frame}


def image (hk : 1 < k) (u : Handle R k F) :=
  nodeCode 5 [plan (write hk (.authored u)),store (seats F)]

def loadPR : PR 1 := two fillPR (field (.proj 0) 1) (field (.proj 0) 2)

theorem load_exact (hk : 1 < k) (u : Handle R k F) :
    unary loadPR (image hk u) = bill (launch hk u) := by
  have run (w : Nat) : unary loadPR w = test fillPR (inspectWord w 1) (inspectWord w 2) := by
    unfold unary loadPR
    rw [runTwo,fieldRun,fieldRun]
    rfl
  rw [run,image]
  simp [inspectNode,plan_exact,launch]

def spendPR (b n : PR m) := one pred (two withdrawPR n b)

theorem spend_run (b n : PR m) (a : Fin m → Nat) (p : Bill) (e : b.eval a = bill p) :
    (spendPR b n).eval a = bill ((withdraw (n.eval a) p).getD .zero) := by
  rw [spendPR,runOne,runTwo,e,withdraw_exact,runPred]
  cases withdraw (n.eval a) p <;> rfl

def unitsPR : PR 2 :=
  let u := PR.proj 0
  let n := PR.proj 1
  node3 4 (spendPR (one loadPR u) n) n .zero

theorem units_exact (hk : 1 < k) (u : Handle R k F) (n : Nat) :
    test unitsPR (image hk u) n = markWord (unitMark (launch hk u) n) := by
  unfold test unitsPR
  rw [node3Exact,spend_run _ _ _ (launch hk u) (by rw [runOne]; exact load_exact hk u)]
  rfl

theorem initial_good (hk : 1 < k) (u : Handle R k F) :
    Good (test unitsPR (image hk u) 0) := by
  rw [units_exact]
  exact ⟨⟨unitMark (launch hk u) 0,⟨certificate hk u⟩⟩,rfl⟩

/-- No command word, success bit, runtime provider or oracle is supplied
to this numeric sequence. The cursor and reader referents are witnesses
in its correctness proof. -/
theorem unit_payment (hk : 1 < k) (u : Handle R k F)
    (h : StockArithmeticTerminal.badRoof (StockIndexedCutTree.bracket F) = true) (n : Nat) :
    let v := test unitsPR (image hk u)
    let s := start u h
    let a := unitMark (launch hk u)
    Good (v n) ∧ Declines (v (n+1)) (v n) ∧
    ∃ i j l, Slice hk s n (a n).bill (a (n+1)).bill i j l ∧
      SelectedReached hk (iterate hk s i).cmd (iterate hk s i).badHere ∧
      ∃ (x : Erase.Landing hk u (iterate hk s i)) (y : Erase.Landing hk u (iterate hk s (i+1))),
        x.paid + j = n ∧ Erase.Window x y (j+1+l) := by
  intro v s a
  obtain ⟨valid,actual⟩ := same_unit hk u h n
  refine ⟨⟨⟨a n,valid⟩,(units_exact hk u n).symm⟩,?_,actual⟩
  unfold v Declines
  rw [units_exact,units_exact,check_exact]
  have e : wallet hk s = launch hk u := seed_price hk u
  have less := (unit_strict hk s n).2
  rw [e] at less
  exact less

def updatePR : PR 3 :=
  let m := PR.proj 0
  let src := PR.proj 1
  let dest := PR.proj 2
  let n := one chargePR src
  node3 4 (spendPR (field m 1) n) (Aperture.Code.add (field m 2) n)
    (one administrativePR dest)

def word (W : ArenaWords R k) (s : Cursor R k) := commandWord W s.cmd

theorem update_exact (hk : 1 < k) (W : ArenaWords R k) (s : Cursor R k) (i : Nat) :
    let t := (StockIndexedUnifiedDeterministic.one hk s).val
    run3 updatePR (markWord (mark hk s i)) (word W s) (word W t) =
      markWord (mark hk t (i+charge s.cmd)) := by
  intro t
  have run (a b c : Nat) : run3 updatePR a b c =
      nodeCode 4 [unary pred (test withdrawPR (unary chargePR b) (inspectWord a 1)),
        inspectWord a 2 + unary chargePR b, unary administrativePR c] := by
    unfold run3 updatePR spendPR
    simp only [node3Exact,runOne,runTwo,runAdd,fieldRun,PR.eval]
    rfl
  rw [run,word,word,charge_exact,administrative_exact]
  simp only [markWord,mark,inspectNode,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.getD_some,withdraw_exact,one_withdraw,optionBill,runPred,Nat.add_sub_cancel]
  rfl

/-- Fixed read-only input, current physical command, current mark. -/
def bundle (key cmd rating : Nat) := nodeCode 6 [key,cmd,rating]

def stepPR (next : PR 2) : PR 1 :=
  let r := field (.proj 0)
  let c := two next (r 1) (r 2)
  node3 6 (r 1) c (three updatePR (r 3) (r 2) c)

theorem step_run (next : PR 2) (key x b : Nat) :
    unary (stepPR next) (bundle key x b) =
      bundle key (test next key x) (run3 updatePR b x (test next key x)) := by
  unfold unary stepPR bundle
  have proj (q : Nat) : cons q Fin.elim0 0 = q := rfl
  simp only [node3Exact,runThree,runTwo,fieldRun,PR.eval,proj,inspectNode,
    List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]

def tracks (next : PR 2) (key : Nat) (hk : 1 < k) (W : ArenaWords R k) (s : Cursor R k) :=
  ∀ i, test next key (word W (iterate hk s i)) = word W (iterate hk s (i+1))

theorem orbit (hk : 1 < k) (W : ArenaWords R k) (s : Cursor R k)
    {next : PR 2} {key : Nat} (step : tracks next key hk W s) (n : Nat) :
    test (iteratePR (stepPR next)) n (bundle key (word W s) (markWord (mark hk s 0))) =
      bundle key (word W (iterate hk s n)) (markWord (sequence hk s n)) := by
  rw [runIteratePR]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk,ih,step_run,step n,sequence,sequence,total_succ]
    exact congrArg (bundle key _) (update_exact hk W (iterate hk s n) _)

#print axioms initial_good
#print axioms unit_payment
#print axioms update_exact
#print axioms orbit

end StockSponsor.Number
