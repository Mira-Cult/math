import SourceProofTransport.Sponsor.StockSponsorStep
import SourceProofTransport.Sponsor.StockSponsorComparison

/-!
**Search terms** · deterministic genuine descent | one-step ordinal |
arbitrary deterministic prefix | every selected macro | funded reentry |
no run length at launch | source-generated budget
-/

set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle Leaf)
open StockLazyUnifiedFront
open StockLazyUnifiedCommand (Instr Cmd readyHead codeTransport)
open StockLazyUnifiedCell (Cell Env Kont)
open StockLazyLogicalPlan (routeIndices)
open StockIndexedCutTree.Full (ILine)

variable {R : Root} {k : Nat} {C F D : Frame}

open StockArithmeticTerminal (bad badRoof badPositive badNegative)
open StockLazyUnifiedPlay
open StockReadyMath (Zig rootBeta)
open StockReadyAll (appendZig reverseZig pathZig rigidEq)
open StockIndexedUnifiedDeterministic (one tryStep iterate oneMacro)
open StockIndexedUnifiedBadPrefix (Cursor)
open StockLazyUnifiedAdminDebt (enters command Block)

open StockIndexedUnifiedDeterministic (oneOfReport oneMacroExact iterateSelected)

/-- Read the current proof configuration. The offset is a past cost and
is initialized to zero at every fresh launch. -/
def mark (hk : 1 < k) (s : Cursor R k) (i : Nat) : Mark :=
  ⟨wallet hk s,i,debt s.cmd⟩

theorem strict_one (hk : 1 < k) (s : Cursor R k) (i : Nat) :
    Below (mark hk (one hk s).val (i+charge s.cmd)) (mark hk s i) := by
  unfold Below mark
  dsimp only
  rw [Nat.add_sub_cancel_left]
  refine ⟨Nat.le_add_right _ _,one_withdraw hk s,?_⟩
  by_cases e : charge s.cmd = 0
  · exact Or.inr (zero_debt hk s e).2
  · exact Or.inl (by omega)

theorem total_succ (hk : 1 < k) (s : Cursor R k) (n : Nat) :
    total hk (n+1) s = total hk n s + charge (iterate hk s n).cmd := by
  induction n generalizing s with
  | zero => simp [total,iterate]
  | succ n ih =>
    change charge s.cmd + total hk (n+1) (one hk s).val =
      (charge s.cmd + total hk n (one hk s).val) + charge (iterate hk s (n+1)).cmd
    rw [ih,iterate_tail hk s n,Nat.add_assoc]

def sequence (hk : 1 < k) (s : Cursor R k) (n : Nat) : Mark :=
  mark hk (iterate hk s n) (total hk n s)

/-- Every actual step passes the executable strict comparison. This
local statement works at arbitrary cursors even before proving that
the starting mark belongs to the well-founded domain. -/
theorem strict_step (hk : 1 < k) (s : Cursor R k) (n : Nat) :
    Below (sequence hk s (n+1)) (sequence hk s n) := by
  unfold sequence
  rw [total_succ]
  exact strict_one hk _ _

theorem sequence_certificate (hk : 1 < k) (s : Cursor R k)
    (issued : Nonempty (Note (wallet hk s))) (n : Nat) :
    Nonempty (Note (sequence hk s n).bill) :=
  spent issued (batch hk s n)

def start (u : Handle R k F) (h : badRoof (bracket F) = true) : Cursor R k :=
  StockIndexedUnifiedBadPrefix.seed u h

def startingNote (hk : 1 < k) (u : Handle R k F) (h : badRoof (bracket F) = true) :
    Note (wallet hk (start u h)) := by
  change Note (price hk (StockLazyUnifiedFront.seed u))
  rw [seed_price]
  exact certificate hk u

/-- The input data give a sequence of *certified* marks, without a
horizon, normalizer, world assignment or choice of future witness. -/
def descent (hk : 1 < k) (u : Handle R k F) (h : badRoof (bracket F) = true) (n : Nat) :
    Certified :=
  ⟨sequence hk (start u h) n,sequence_certificate hk (start u h) ⟨startingNote hk u h⟩ n⟩

theorem descent_exact (hk : 1 < k) (u : Handle R k F) (h : badRoof (bracket F) = true) (n : Nat) :
    let s := iterate hk (start u h) n
    let t := iterate hk (start u h) (n+1)
    ClosedBadStep hk s.cmd s.badHere t.cmd t.badHere ∧ SelectedReached hk t.cmd t.badHere ∧
    withdraw (charge s.cmd) (descent hk u h n).val.bill = some (descent hk u h (n+1)).val.bill ∧
    (charge s.cmd = 0 → debt t.cmd < debt s.cmd) ∧
    Before (descent hk u h (n+1)) (descent hk u h n) := by
  intro s t
  exact ⟨(one hk s).property,iterateSelected hk (start u h) (.seed u h) (n+1),
    one_withdraw hk s,fun e => (zero_debt hk s e).2,strict_step hk (start u h) n⟩

theorem block_iterate {hk : 1 < k} {n : Nat} {x : Cmd (Code R k) k C} {y : Cmd (Code R k) k D}
    {old : badRoof (bracket C) = true} {last : badRoof (bracket D) = true}
    (w : Block hk x old n y last) :
    iterate hk (⟨C,x,old⟩ : Cursor R k) n = ⟨D,y,last⟩ := by
  induction w with
  | stop => rfl
  | @step C D F x y z old good final n live actual tail ih =>
    rw [iterate_tail,oneOfReport hk (⟨C,x,old⟩ : Cursor R k) actual]
    exact ih

/-- Accounting over the existing entry-to-first-entry macro. The
payment for the source head precedes every internal application. -/
theorem strict_macro (hk : 1 < k) (s : Cursor R k) (entry : enters s.cmd)
    (root : SelectedReached hk s.cmd s.badHere) (i : Nat) :
    ∃ (n : Nat) (t : Cursor R k),
      oneMacro hk s = some (n+1,t) ∧ iterate hk s (n+1) = t ∧
      SelectedReached hk t.cmd t.badHere ∧ enters t.cmd ∧
      n ≤ command (one hk s).val.cmd + 1 ∧
      0 < total hk (n+1) s ∧ total hk (n+1) s ≤ 1 + 3*n ∧
      Spends (total hk (n+1) s) (wallet hk s) (wallet hk t) ∧
      Below (mark hk t (i+total hk (n+1) s)) (mark hk s i) := by
  obtain ⟨n,t,rooted,fin,hit,bound,block,_⟩ := oneMacroExact hk s entry root
  have eq : iterate hk s (n+1) = t := (iterate_tail hk s n).trans (block_iterate block)
  have w := batch hk s (n+1)
  rw [eq] at w
  have len : 0 < total hk (n+1) s ∧ total hk (n+1) s ≤ 1 + 3*n := by
    rw [total,charge_entry entry]
    have h := total_bound hk (one hk s).val n
    omega
  refine ⟨n,t,hit,eq,rooted,fin,bound,len.1,len.2,w,?_⟩
  unfold Below mark
  dsimp only
  rw [Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right _ _,withdraw_iff.mpr w,Or.inl (by omega)⟩

theorem no_chain (f : Nat → Certified) (step : ∀ n, Before (f (n+1)) (f n)) : False := by
  have terminal (x : Certified) : ∀ n, f n = x → False := by
    induction x using before_wf.induction with
    | h x ih =>
      intro n eq
      exact ih (f (n+1)) (eq ▸ step n) (n+1) rfl
  exact terminal (f 0) 0 rfl

theorem no_bad_handle (hk : 1 < k) (u : Handle R k F) (h : badRoof (bracket F) = true) :
    False :=
  no_chain (descent hk u h) (fun n => (descent_exact hk u h n).2.2.2.2)

#print axioms strict_step
#print axioms descent_exact
#print axioms strict_macro
#print axioms no_bad_handle

end StockSponsor
