import StockSponsorComparePR
import StockSponsorUnit
import StockIndexedUnifiedPRRawDebt
import StockIndexedUnifiedPRRawPlay

/-!
**Search terms** · numeric charge | actual raw command | 0–3 payments |
signed view | finite administrative debt | primitive recursive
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


def countPR : PR 1 :=
  let p := field (.proj 0) 2
  let q := field (.proj 0) 3
  let low := constant 1
  let mid := constant 2
  let high := constant 3
  let core := matchTag p 62 high (matchTag p 69 low mid)
  let pc := matchTag q 58 high (matchTag q 65 mid core)
  matchTag p 58 low (matchTag p 59 low (matchTag p 66 low (matchTag p 67 low pc)))

def count (x y : Nat) :=
  let p := inspectWord x 0
  let q := inspectWord y 0
  let core := if p = 62 then 3 else if p = 69 then 1 else 2
  let pc := if q = 58 then 3 else if q = 65 then 2 else core
  if p = 58 then 1 else if p = 59 then 1 else if p = 66 then 1 else if p = 67 then 1 else pc

theorem count_run (w : Nat) :
    unary countPR w = count (inspectWord w 2) (inspectWord w 3) := by
  unfold unary countPR
  simp only [matchTagRun,fieldRun,constantExact,PR.eval]
  rfl

theorem count_exact (W : ArenaWords R k) {a b : RichGentzen.E}
    (p : PHead (Code R k) k C a) (q : NHead (Code R k) k C b) :
    count (cellWord W p.value) (cellWord W q.value) = headCount p q := by
  cases p with
  | core pc =>
    cases q with
    | core qc =>
      cases pc <;> cases qc <;> simp [count,cellWord,inspectNode,PHead.value,NHead.value,
        PCore.value,NCore.value,headCount,principalCount]
    | neutral | negOut =>
      cases pc <;> simp [count,cellWord,inspectNode,PHead.value,NHead.value,PCore.value,headCount]
  | _ => simp [count,cellWord,inspectNode,PHead.value,headCount]

def chargePR : PR 1 :=
  let x := PR.proj 0
  let pay := constant 1
  matchTag x 85 pay
    (matchTag x 86 (one countPR (one preludePR x))
      (matchTag x 87 (matchTag (field x 2) 42 pay .zero)
        (matchTag (field x 3) 74 pay .zero)))

theorem charge_run (w : Nat) : unary chargePR w =
    let tag := inspectWord w 0
    if tag = 85 then 1
    else if tag = 86 then unary countPR (unary preludePR w)
    else if tag = 87 then if inspectWord (inspectWord w 2) 0 = 42 then 1 else 0
    else if inspectWord (inspectWord w 3) 0 = 74 then 1 else 0 := by
  unfold unary chargePR
  simp only [matchTagRun,fieldRun,constantExact,runOne,PR.eval]
  rfl

theorem charge_exact (W : ArenaWords R k) (c : Cmd (Code R k) k C) :
    unary chargePR (commandWord W c) = charge c := by
  rw [charge_run]
  cases c with
  | exec => simp [commandWord,inspectNode,charge]
  | play p q z =>
    simp only [preludeExact,count_run]
    simp [commandWord,headsWord,inspectNode,count_exact,charge]
  | arith d => cases d <;> simp [commandWord,inspectNode,charge,lineWord]
  | retLine d j => cases j <;> simp [commandWord,inspectNode,charge,kontWord]

def administrativePR : PR 1 :=
  matchTag (.proj 0) 85 .zero (inc (one debtPR (.proj 0)))

theorem administrative_exact (W : ArenaWords R k) (c : Cmd (Code R k) k C) :
    unary administrativePR (commandWord W c) = debt c := by
  have run (w : Nat) : unary administrativePR w =
      if inspectWord w 0 = 85 then 0 else unary debtPR w + 1 := by
    unfold unary administrativePR
    rw [matchTagRun,runInc,runOne]
    rfl
  rw [run,debtExact]
  cases c <;> simp [debt,commandWord,inspectNode]

#print axioms charge_exact
#print axioms administrative_exact

end StockSponsor.Number
