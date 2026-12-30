import SourceProofTransport.Sponsor.StockSponsorOmega
import StockSponsorReader

/-!
**Search terms** · unit withdrawals | cofinal synchronization | positive
payment | crossing a proof step | strict unit sequence from launch alone

Each individual payment lies in one actual deterministic step. No
oracle for future cursors is needed to compute the sequence of Bills.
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
open Z3Source
open StockLazyShellLocal (rootHandle canonicalRoot)
open StockIndexedUnifiedBadTotal (contradiction root01 source01)
open StockIndexedUnifiedDeterministic (contradiction01)


theorem Spends.split {n m : Nat} {a b : Bill} (r : Spends (n+m) a b) :
    ∃ c, Spends n a c ∧ Spends m c b := by
  induction n generalizing a with
  | zero => exact ⟨a,.nil _,by simpa using r⟩
  | succ n ih =>
    rw [Nat.succ_add] at r
    cases r with
    | step e w =>
      obtain ⟨c,l,t⟩ := ih w
      exact ⟨c,.step e l,t⟩

/-- The first step paying the next unit occurs after at most the
current debt many zero-charge steps. -/
theorem positive_future (hk : 1 < k) (s : Cursor R k) :
    ∃ i, i ≤ debt s.cmd ∧ total hk i s = 0 ∧ 0 < charge (iterate hk s i).cmd := by
  generalize eq : debt s.cmd = d
  induction d using Nat.strongRecOn generalizing s with
  | ind d ih =>
    by_cases zero : charge s.cmd = 0
    · have lt := (zero_debt hk s zero).2
      obtain ⟨i,le,e,pos⟩ := ih _ (eq ▸ lt) (one hk s).val rfl
      exact ⟨i+1,by omega,by rw [total,zero,e],by rw [iterate_tail]; exact pos⟩
    · exact ⟨0,Nat.zero_le _,rfl,Nat.pos_of_ne_zero zero⟩

theorem crossing (hk : 1 < k) (s : Cursor R k) (n : Nat) :
    ∃ i, total hk i s ≤ n ∧ n < total hk (i+1) s := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    obtain ⟨i,_,zero,pos⟩ := positive_future hk s
    by_cases hit : n < charge (iterate hk s i).cmd
    · exact ⟨i,by omega,by rw [total_succ,zero]; omega⟩
    let t := iterate hk s (i+1)
    obtain ⟨j,lo,hi⟩ := ih (n - charge (iterate hk s i).cmd) (by omega) t
    have add (m : Nat) : total hk (i+1+m) s =
        charge (iterate hk s i).cmd + total hk m t := by
      induction m with
      | zero => rw [Nat.add_zero,total_succ,zero,Nat.zero_add]; rfl
      | succ m e =>
        have a : iterate hk s (i+1+m) = iterate hk t m := by
          clear e
          induction m with
          | zero => rfl
          | succ m h => exact congrArg (fun v => (one hk v).val) h
        rw [← Nat.add_assoc,total_succ,e,a,total_succ hk t,Nat.add_assoc]
    exact ⟨i+1+j,by rw [add]; omega,by rw [Nat.add_assoc,add]; omega⟩

/-- The unit transition is computed by the Bill alone. Its two ends
subdivide the exact payment of one genuine predecessor cursor. -/
structure Slice (hk : 1 < k) (s : Cursor R k) (n : Nat) (b c : Bill) (i j l : Nat) : Prop where
  step : ClosedBadStep hk (iterate hk s i).cmd (iterate hk s i).badHere
    (iterate hk s (i+1)).cmd (iterate hk s (i+1)).badHere
  offset : total hk i s + j = n
  count : j+1+l = charge (iterate hk s i).cmd
  shallow : j+1+l ≤ 3
  paid : Spends j (wallet hk (iterate hk s i)) b
  unit : b.next? = some c
  rest : Spends l c (wallet hk (iterate hk s (i+1)))

theorem subdivide (hk : 1 < k) (s : Cursor R k) (n : Nat) :
    ∃ b c i j l, Slice hk s n b c i j l ∧
      withdraw n (wallet hk s) = some b ∧ withdraw (n+1) (wallet hk s) = some c := by
  obtain ⟨i,lo,hi⟩ := crossing hk s n
  rw [total_succ] at hi
  let t := iterate hk s i
  let j := n - total hk i s
  let l := charge t.cmd - (j+1)
  have off : total hk i s + j = n := by omega
  have sum : charge t.cmd = j+(l+1) := by unfold t l j; unfold t; omega
  have w := one_spends hk t
  rw [sum] at w
  obtain ⟨b,pay,r⟩ := w.split
  cases r with
  | @step _ c _ _ unit rest =>
    have first := (batch hk s i).trans pay
    rw [off] at first
    have small := charge_bound t.cmd
    exact ⟨b,c,i,j,l,⟨(one hk t).property,off,by change _ = charge t.cmd; omega,
      by omega,pay,unit,rest⟩,withdraw_iff.mpr first,withdraw_iff.mpr (first.trans (.one unit))⟩

def unitMark (a : Bill) (n : Nat) : Mark :=
  ⟨(withdraw n a).getD .zero,n,0⟩

theorem at_cursor (hk : 1 < k) (s : Cursor R k) (i : Nat) :
    (unitMark (wallet hk s) (total hk i s)).bill = wallet hk (iterate hk s i) := by
  simp only [unitMark,withdraw_iff.mpr (batch hk s i),Option.getD_some]

theorem unit_strict (hk : 1 < k) (s : Cursor R k) (n : Nat) :
    let b := wallet hk s
    (unitMark b n).bill.next? = some (unitMark b (n+1)).bill ∧
    Below (unitMark b (n+1)) (unitMark b n) := by
  intro b
  obtain ⟨p,q,_,_,_,z,ep,eq⟩ := subdivide hk s n
  simp only [b,unitMark,ep,eq,Option.getD_some,Below,Nat.add_sub_cancel_left]
  exact ⟨z.unit,Nat.le_succ _,withdraw_iff.mpr (.one z.unit),Or.inl (Nat.lt_succ_self _)⟩

theorem same_unit (hk : 1 < k) (u : Handle R k F)
    (h : badRoof (bracket F) = true) (n : Nat) :
    let s := start u h
    let b := launch hk u
    Nonempty (Note (unitMark b n).bill) ∧
    ∃ i j l, Slice hk s n (unitMark b n).bill (unitMark b (n+1)).bill i j l ∧
      SelectedReached hk (iterate hk s i).cmd (iterate hk s i).badHere ∧
      ∃ (x : Erase.Landing hk u (iterate hk s i)) (y : Erase.Landing hk u (iterate hk s (i+1))),
        x.paid + j = n ∧ Erase.Window x y (j+1+l) := by
  intro s b
  have init : wallet hk s = b := seed_price hk u
  obtain ⟨p,q,i,j,l,z,ep,eq⟩ := subdivide hk s n
  rw [init] at ep eq
  simp only [unitMark,ep,eq,Option.getD_some]
  obtain ⟨x,px,_⟩ := Erase.actual_prefix hk u h i
  obtain ⟨y,w⟩ := (Erase.same_step x).2
  exact ⟨spent ⟨certificate hk u⟩ (withdraw_iff.mp ep),i,j,l,z,
    StockIndexedUnifiedDeterministic.iterateSelected hk s (.seed u h) i,
    x,y,px ▸ z.offset,by rw [z.count]; exact w⟩

#print axioms subdivide
#print axioms unit_strict
#print axioms same_unit

end StockSponsor
