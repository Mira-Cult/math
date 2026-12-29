import OperationalCommon.WOIssue.StockSponsorLiveWOIssue


/-!
**Search terms** · arbitrary runtime count with the same depth | chronological prefix
of a dependent recurrence. Start each step on the returned previous tape.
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

variable {D : Nat → Type}

def loop (step : ∀ i, D i → Job (D (i+1))) (l : Nat) :
    (n i : Nat) → i+n = l → D i → Job (D l)
  | 0,i,p,u => .done (cast (congrArg D (show i = l from p)) u)
  | n+1,i,p,u => bind n (step i u) (loop step l n (i+1) (by omega))

theorem paidLoop (step : ∀ i, D i → Job (D (i+1))) (xs : ∀ i, D i) (l : Nat)
    (a : ∀ i, i < l → Paid h (step i (xs i)) (xs (i+1))) (n i : Nat) (p : i+n = l) :
    Paid (h+1) (loop step l n i p (xs i)) (xs l) ∧
      Small n (loop step l n i p (xs i)) := by
  induction n generalizing i with
  | zero =>
    have e : i = l := p
    subst i
    exact ⟨.done _,trivial⟩
  | succ n ih =>
    obtain ⟨u,v⟩ := ih (i+1) (by omega)
    have t := a i (by omega)
    let k := loop step l n (i+1) (by omega)
    rw [loop]
    exact ⟨t.bind (k := k) v u,smallBind (k := k) v t⟩

#print axioms paidLoop

end Job

end Reserve

end StockSponsor.Live.WOEditor
