import StockSponsorFocus
import SourceProofTransport.Sponsor.StockSponsorDescent

/-!
**Search terms** · one generated E launch | Stock to E |
source occurrence budget | finite actual zero-span debt |
quiet polymorphic erasure | all selected macros
-/

set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Erase
open Aperture.Pure renaming extend → put
open Aperture.Pure.Oracle (E Data Env Job)
open Aperture.Descent (Stream)
open Aperture.Tier.RigidLazyCompiler (FocusSpan QuietCode)
open Aperture.Tier.GentzenTypedECompositional.OnlineQuote (Actual)
open Aperture.Tier.Source.AndIntro (pairBody openBoth)

open StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)
open StockLazyUnifiedCommand (Cmd)
open StockLazyUnifiedFront (Code ClosedBadStep SelectedReached)
open StockArithmeticTerminal (badRoof)
open StockIndexedUnifiedBadPrefix (Cursor)
open StockIndexedUnifiedDeterministic (one iterate oneMacro)
open StockLazyUnifiedAdminDebt (enters command)

variable {R : Root} {k : Nat} {F C : Frame}


/-- Erase the initialized ambient frame using the same argument grammar
as the interior. No logical oracle or numeric parameter is introduced. -/
def sinkArg : RichGentzen.E → Arg
  | .conj a b => .two (inspectPair b) (sinkArg a) (sinkArg b)
  | _ => .one .stop .unit

def seatArg : RichGentzen.Signed → Arg
  | .pos _ => .one .stop .unit
  | .neg a => sinkArg a

theorem sink_exact (a : RichGentzen.E) (g : Store) : (sinkArg a).fill g = sink a := by
  induction a with
  | conj a b ih jh => simp only [sinkArg,Arg.fill,sink,ih,jh]
  | _ => rfl

theorem seat_exact (m : RichGentzen.Signed) (g : Store) : (seatArg m).fill g = desk m := by
  cases m with
  | pos => rfl
  | neg a => exact sink_exact a g

def seatAll : Frame → Plan → Plan
  | [],p => p
  | r::F,p => seatAll F (.push (seatArg r.sign) p)

theorem seated (F : Frame) (p : Plan) : (seatAll F p).fill [] = p.fill (seats F) := by
  induction F generalizing p with
  | nil => rfl
  | cons r F ih =>
    rw [seatAll,ih,Plan.fill,seat_exact]
    rfl

def program (hk : 1 < k) (u : Handle R k F) : E :=
  .bind .zero (emit blank (seatAll F (write hk (.authored u))))

theorem quiet (hk : 1 < k) (u : Handle R k F) : QuietCode (program hk u) :=
  .bind .zero (quietPlan _ _)

theorem live (hk : 1 < k) (s : Cursor R k) : wallet hk s ≠ .zero := by
  rcases s with ⟨C,x,old⟩
  change price hk x ≠ .zero
  cases x with
  | exec c g => rw [enter_exact hk c g old]; nofun
  | _ => nofun

theorem wait_entry {hk : 1 < k} {s : Cursor R k} (h : waiting (wallet hk s)) :
    enters s.cmd := by
  rcases s with ⟨C,x,old⟩
  change waiting (price hk x) at h
  cases x with
  | exec => exact True.intro
  | _ => exact False.elim h

/-- Ceiling on consecutive zero-focus moves. It can be read directly
from the active command and its bill, including dormant siblings. -/
def quietDebt (hk : 1 < k) (s : Cursor R k) : Nat :=
  height (wallet hk s) + debt s.cmd

theorem launch_focus (hk : 1 < k) (u : Handle R k F)
    (bad : badRoof (bracket F) = true) (ρ : Env) :
    ∃ n j, FocusSpan n (.run (program hk u) ρ) j ∧ Linked (wallet hk (start u bad)) j := by
  let p := seatAll F (write hk (.authored u))
  have e : p.fill [] = wallet hk (start u bad) :=
    (seated F _).trans (seed_price hk u).symm
  have ok : p.fill [] ≠ .zero := e.symm ▸ live hk (start u bad)
  obtain ⟨n,j,t,h,_⟩ := prepare (base ρ) p ok
  exact ⟨_,j,.bind (h:=1) (fun _ => .zero) t,e ▸ h⟩

/-- A single genuine Stock transition advances this very E focus.
Zero E time forces a strict decrease of a single finite debt, including
the case of a source instruction which erased completely. -/
theorem one_focus (hk : 1 < k) (s : Cursor R k) {j : Job} (h : Linked (wallet hk s) j) :
    let t := (one hk s).val
    ∃ n z, FocusSpan n j z ∧ Linked (wallet hk t) z ∧
      (n = 0 → quietDebt hk t < quietDebt hk s) := by
  intro t
  obtain ⟨n,z,span,linked,zero⟩ := travel h (one_spends hk s) (live hk t)
  refine ⟨n,z,span,linked,?_⟩
  intro he
  unfold quietDebt
  by_cases charge0 : charge s.cmd = 0
  · obtain ⟨same,less⟩ := zero_debt hk s charge0
    rw [same]
    exact Nat.add_lt_add_left less _
  · obtain ⟨wait,less⟩ := zero he (Nat.pos_of_ne_zero charge0)
    rw [entry_debt (wait_entry (s:=t) wait),Nat.add_zero]
    exact Nat.lt_of_lt_of_le less (Nat.le_add_right _ _)

theorem macro_focus (hk : 1 < k) (s : Cursor R k) (e : enters s.cmd)
    (root : SelectedReached hk s.cmd s.badHere) (i : Nat) {j : Job} (h : Linked (wallet hk s) j) :
    ∃ (n : Nat) (t : Cursor R k) (m : Nat) (z : Job),
      oneMacro hk s = some (n+1,t) ∧ iterate hk s (n+1) = t ∧
      SelectedReached hk t.cmd t.badHere ∧ enters t.cmd ∧
      FocusSpan m j z ∧ Linked (wallet hk t) z ∧
      (m = 0 → quietDebt hk t < quietDebt hk s) ∧
      0 < total hk (n+1) s ∧ total hk (n+1) s ≤ 1+3*n ∧
      Spends (total hk (n+1) s) (wallet hk s) (wallet hk t) ∧
      Below (mark hk t (i+total hk (n+1) s)) (mark hk s i) := by
  obtain ⟨n,t,hit,path,rooted,fin,_,pos,sz,pay,lt⟩ := strict_macro hk s e root i
  obtain ⟨m,z,span,linked,decr⟩ := travel h pay (live hk t)
  refine ⟨n,t,m,z,hit,path,rooted,fin,span,linked,?_,pos,sz,pay,lt⟩
  intro none
  unfold quietDebt
  rw [entry_debt e,entry_debt fin,Nat.add_zero,Nat.add_zero]
  exact (decr none pos).2

#print axioms program
#print axioms launch_focus
#print axioms one_focus
#print axioms macro_focus

end StockSponsor.Erase
