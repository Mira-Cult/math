import GentzenSocketAdmission
import GentzenSocketSweep

/-! The tariff is iterated primitive recursion over ordinary natural numbers, not function-level iteration. No answer, execution trace, normalized proof or supply oracle is an input. -/
namespace Gentzen.Reducer.Mix
open Z3Source
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000
set_option pp.proofs false

variable {D b : Nat} {w : World}

def series (b : Nat) : Nat → Nat
  | 0 => b
  | d+1 => let h := series b d; h + row h

theorem seriesStep (b d : Nat) : series b (d+1) = series (b+row b) d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [series] at ih ⊢; rw [ih]

/-- The bound is ghost data. Suspending it prevents strict evaluation of
    an unused (typically huge) reserve between two consecutive sweeps. -/
def finishAux : {D : Nat} → (q : Unit → Nat) → Ticket D (q ()) w → Ticket 0 (series (q ()) D) w
  | 0, _, x => x
  | d+1, q, x => by
    rw [seriesStep]
    exact finishAux (D:=d) (fun _ => q () + row (q ())) (dropRank x)
termination_by structural D => D

def finish (x : Ticket D b w) : Ticket 0 (series b D) w :=
  finishAux (fun _ => b) x

def mark (p : Pf) := series (startCost p) (levels p)

def stagedBudget (p : Pf) := mark p + mark p

structure Staged (c : Ctx) (p : Pf) (q : Seq) where
  out : Done c q.ant q.suc
  receipt : Bill
  fits : receipt.charge ≤ stagedBudget p

def staged {c : Ctx} {p : Pf} {q : Seq} (h : infer c p = some q) : Staged c p q :=
  let a := finish (enter h)
  ⟨read a.proof,.thenDo a.bill (.single (.render a.height)),Nat.add_le_add a.paid a.size⟩

theorem stratified {c : Ctx} {p : Pf} {q : Seq} (h : infer c p = some q) :
    let y := staged h
    infer c y.out.code = some q ∧ Relative y.out.code ∧
      (y.receipt.word.map Action.price).sum ≤ stagedBudget p :=
  ⟨(staged h).out.ok,(staged h).out.normal,by rw [Bill.price];exact (staged h).fits⟩

end Gentzen.Reducer.Mix

#print axioms Gentzen.Reducer.Mix.seriesStep
#print axioms Gentzen.Reducer.Mix.finish
#print axioms Gentzen.Reducer.Mix.stagedBudget
#print axioms Gentzen.Reducer.Mix.staged
#print axioms Gentzen.Reducer.Mix.stratified
