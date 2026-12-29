import OperationalCommon.WOIssue.StockSponsorLiveWOIssue


/-!
**Search terms** · gather a dependent tuple of actual recursive answers | port order,
including arity zero, with one counter for the whole arity.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)


namespace Reserve
open Graph (GState GBox GOp follow follow_append)
open KB (Word before)
variable {g d n i j a h : Nat} {l : List GBox} {x y : GBox} {r w : Word}

namespace Job
variable {A B : Type} {s : Job A} {z : A} {k : A → Job B} {y : B}
  {e : Event} {f : Unit → Job A}

def high : (n : Nat) → (Fin n → Nat) → Nat
  | 0,_ => 0
  | n+1,f => max (f 0) (high n fun i => f i.succ)

theorem leHigh (f : Fin n → Nat) (i : Fin n) : f i ≤ high n f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [high]
    cases i using Fin.cases with
    | zero => exact Nat.le_max_left _ _
    | succ j => exact Nat.le_trans (ih (fun r => f r.succ) j) (Nat.le_max_right _ _)

def put {A : Fin (n+1) → Type} (x : A 0) (u : ∀ i : Fin n, A i.succ) : ∀ i, A i :=
  Fin.cases x u

def gather : (n : Nat) → (A : Fin n → Type) → (∀ i, Job (A i)) → Job (∀ i, A i)
  | 0,_,_ => wrapZero (emit .tuple fun _ i => Fin.elim0 i)
  | n+1,A,t => bind (n+1) (t 0) fun x =>
      map (put (A := A) x) (gather n (fun i => A i.succ) fun i => t i.succ)

theorem paidGather (A : Fin n → Type) (t : ∀ i, Job (A i)) (u : ∀ i, A i)
    (a : ∀ i, Paid h (t i) (u i)) :
    Paid (h+1) (gather n A t) u ∧ Small (n+1) (gather n A t) := by
  induction n with
  | zero =>
    have e : u = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
    rw [gather,e]
    have x := paidEmit h .tuple (fun _ i => Fin.elim0 i : Unit → ∀ i, A i)
    exact ⟨x.wrapped,x.small⟩
  | succ n ih =>
    obtain ⟨v,b⟩ := ih (fun i => A i.succ) (fun i => t i.succ) (fun i => u i.succ)
      (fun i => a i.succ)
    have e : put (A := A) (u 0) (fun i => u i.succ) = u := by
      funext i
      cases i using Fin.cases <;> rfl
    let k := fun x => map (put (A := A) x)
      (gather n (fun i => A i.succ) fun i => t i.succ)
    have l : Small (n+1) (k (u 0)) := b.map _
    have q := v.map (put (A := A) (u 0))
    rw [e] at q
    rw [gather]
    exact ⟨(a 0).bind (k := k) l q, smallBind (k := k) l (a 0)⟩

#print axioms paidGather

end Job

end Reserve

end StockSponsor.Live.WOEditor
