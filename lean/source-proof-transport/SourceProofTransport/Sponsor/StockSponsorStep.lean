import SourceProofTransport.Sponsor.StockSponsorDebit

/-!
**Search terms** · deterministic selector | one-step budget equation |
finite stutter debt | strict withdrawal | selected publication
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

open StockIndexedUnifiedDeterministic (tryStepTotal oneOfReport)

theorem try_price (hk : 1 < k) (s : Cursor R k)
    (u : {t : Cursor R k // ClosedBadStep hk s.cmd s.badHere t.cmd t.badHere})
    (hit : tryStep hk s = some u) :
    receipt hk s.badHere (next hk s.cmd) = price hk u.val.cmd := by
  unfold tryStep at hit
  split at hit
  · rename_i a eq
    cases Option.some.inj hit
    exact congrArg (receipt hk s.badHere) eq
  · rename_i p eq
    split at hit
    · contradiction
    · rename_i q ok
      cases Option.some.inj hit
      rw [material_eq hk p] at ok
      cases Option.some.inj ok
      exact congrArg (receipt hk s.badHere) eq
  · rename_i g m e eq
    rw [guard_eq hk g,Option.map_some] at hit
    cases Option.some.inj hit
    exact congrArg (receipt hk s.badHere) eq
  · contradiction

def wallet (hk : 1 < k) (s : Cursor R k) := price hk s.cmd

theorem one_spends (hk : 1 < k) (s : Cursor R k) :
    Spends (charge s.cmd) (wallet hk s) (wallet hk (one hk s).val) := by
  have h := exact_debit hk s.cmd s.badHere
  rw [try_price hk s (one hk s) (Option.some_get (tryStepTotal hk s)).symm] at h
  exact h

theorem one_withdraw (hk : 1 < k) (s : Cursor R k) :
    withdraw (charge s.cmd) (wallet hk s) = some (wallet hk (one hk s).val) :=
  withdraw_iff.mpr (one_spends hk s)

def debt (x : Cmd (Code R k) k C) : Nat :=
  match x with
  | .exec .. => 0
  | _ => command x + 1

theorem entry_debt {x : Cmd (Code R k) k C} (e : enters x) : debt x = 0 := by
  cases x <;> first | rfl | contradiction

theorem other_debt {x : Cmd (Code R k) k C} (e : ¬ enters x) : debt x = command x + 1 := by
  cases x <;> first | rfl | exact False.elim (e True.intro)

theorem admin_debt (hk : 1 < k) (s : Cursor R k) (h : ¬ enters s.cmd) :
    debt (one hk s).val.cmd < debt s.cmd := by
  obtain ⟨D,y,good,act⟩ := StockLazyUnifiedAdminDebt.nonEntryCanStep hk s.cmd s.badHere h
  have e := StockLazyUnifiedAdminDebt.exactSelectedMove hk s.cmd s.badHere y good act
  rw [oneOfReport hk s act,other_debt h]
  change debt y < _
  by_cases j : enters y
  · rw [entry_debt j]; omega
  · rw [other_debt j]
    exact Nat.succ_lt_succ ((e.resolve_left h).resolve_left j)

theorem zero_debt (hk : 1 < k) (s : Cursor R k) (h : charge s.cmd = 0) :
    wallet hk s = wallet hk (one hk s).val ∧ debt (one hk s).val.cmd < debt s.cmd := by
  have actual := one_withdraw hk s
  rw [h,withdraw] at actual
  exact ⟨Option.some.inj actual,admin_debt hk s (fun e => by rw [charge_entry e] at h; cases h)⟩

/-- Exact debit count for a requested finite prefix. It is never fed
back into the launch certificate. -/
def total (hk : 1 < k) : Nat → Cursor R k → Nat
  | 0,_ => 0
  | n+1,s => charge s.cmd + total hk n (one hk s).val

theorem iterate_tail (hk : 1 < k) (s : Cursor R k) (n : Nat) :
    iterate hk s (n+1) = iterate hk (one hk s).val n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun t => (one hk t).val) ih

theorem batch (hk : 1 < k) (s : Cursor R k) (n : Nat) :
    Spends (total hk n s) (wallet hk s) (wallet hk (iterate hk s n)) := by
  induction n generalizing s with
  | zero => exact .nil _
  | succ n ih =>
    rw [total,iterate_tail]
    exact (one_spends hk s).trans (ih _)

theorem total_bound (hk : 1 < k) (s : Cursor R k) (n : Nat) : total hk n s ≤ 3*n := by
  induction n generalizing s with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h := ih (one hk s).val
    have a := charge_bound s.cmd
    rw [total]
    omega

#print axioms one_withdraw
#print axioms zero_debt
#print axioms batch

end StockSponsor
