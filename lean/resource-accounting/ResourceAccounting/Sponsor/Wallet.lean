import ResourceAccounting.Sponsor.Queue

/-!
**Search terms** · compute the exact balance from the sponsored Live queue,
independently of the proof normalizer and its log. Simultaneous accounting
for both sides of a fork, zero-cost steps paid by the existing debt.
This is a total hereditary computation. No PR bound on that computation
is assumed.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen

/-- Only the queue of unspent bills is inspected. -/
structure Wallet where
  queue : Queue
  backed : Backed queue

namespace Wallet
def drop (q p : Wallet) := pop p.queue = some q.queue

private theorem terminates (p : Queue) (h : Acc Falls ⟨p,0⟩) (b : Backed p) :
    Acc drop ⟨p,b⟩ := by
  generalize e : (⟨p,0⟩ : Dial) = x at h
  induction h generalizing p with
  | intro x _ ih =>
    subst x
    constructor
    intro z a
    exact ih ⟨z.queue,0⟩ ⟨1,Moves.one a,by simp⟩ _ _ rfl

instance : WellFoundedRelation Wallet where
  rel := drop
  wf := ⟨fun p => terminates p.queue (funded_wf _ p.backed) p.backed⟩

def balance (p : Wallet) : Nat :=
  match h : pop p.queue with
  | none => 0
  | some q => balance ⟨q,p.backed.pop h⟩ + 1
termination_by p
decreasing_by exact h

variable {p q : Queue} {n : Nat}

theorem empty (v : Total p n) (h : pop p = none) : n = 0 := by
  cases v with
  | nil => rfl
  | cons x _ => cases x <;> contradiction

theorem exact_total (x : Wallet) (w : Total x.queue n) : balance x = n := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    rw [balance]
    split
    · rename_i e
      exact (empty w e).symm
    · rename_i y e
      obtain ⟨m,v,rfl⟩ := w.pop e
      exact congrArg Nat.succ (ih m (Nat.lt_succ_self _) _ v)

theorem paid (b : Backed p) (h : Moves n p q) :
    balance ⟨p,b⟩ = balance ⟨q,b.moves h⟩ + n := by
  obtain ⟨_,w⟩ := b.total
  obtain ⟨_,v,e⟩ := w.moves h
  exact (exact_total _ w).trans (e.trans (congrArg (· + n) (exact_total _ v).symm))

theorem exact_spend (b : Backed p) (h : Moves n p []) : balance ⟨p,b⟩ = n := by
  rw [paid b h,exact_total _ (show Total [] 0 from .nil),Nat.zero_add]

end Wallet
#print axioms Wallet.balance
#print axioms Wallet.paid
#print axioms Wallet.exact_spend
end StockSponsor.Live.Gentzen
