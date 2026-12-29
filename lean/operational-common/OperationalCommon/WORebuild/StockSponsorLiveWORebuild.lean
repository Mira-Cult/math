import OperationalCommon.WOSpool.StockSponsorLiveWOSpool
import OperationalCommon.WOEvents.StockSponsorLiveWOEvents


/-!
**Search terms** · balanced proof output | exact flat spool length and full recovery
from the instruction list alone | one counter on already returned material.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)


namespace Reserve
open Graph (GState GBox GOp follow follow_append)
open KB (Word before)
variable {g d n i j a h : Nat} {l : List GBox} {x y : GBox} {r w : Word}

namespace Spool
open StockInferVisitBound (nodes)

open Job (Paid events)

def power (f : State → State) : Nat → State → State
  | 0,s => s
  | n+1,s => power f n (f s)

theorem last (f : State → State) (n : Nat) (s : State) :
    power f (n+1) s = f (power f n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [power,ih]; rfl

theorem walk (n : Nat) (s : State) (h : weight s.1 = n) :
    (power send n s).1 = [] ∧ (power send n s).2.length = s.2.length+n ∧
    power receive n (power send n s) = s := by
  induction n generalizing s with
  | zero => exact ⟨empty _ h,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨q,l⟩ := s
    cases q with
    | nil => contradiction
    | cons p q =>
      obtain ⟨a,b,c⟩ := pop p q l
      change weight (p::q) = _ at h
      obtain ⟨u,v,w⟩ := ih (send (p::q,l)) (Nat.succ.inj (b.trans h))
      rw [power,v,last receive,w,a,c]
      exact ⟨u,by dsimp; omega,rfl⟩

def batch (e : Event) (f : State → State) : Nat → State → Job State
  | 0,s => .done s
  | n+1,s => .due [n] e fun _ => batch e f n (f s)

theorem paid (e : Event) (f : State → State) (n : Nat) (s : State) :
    Paid 1 (batch e f n s) (power f n s) ∧
    events (batch e f n s) = List.replicate n e := by
  induction n generalizing s with
  | zero => exact ⟨.done _,rfl⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (f s)
    rw [batch,power,events,b,List.replicate_succ]
    refine ⟨.due (Nat.le_refl 1) ?_ a,rfl⟩
    cases n with
    | zero => rfl
    | succ n => simp [batch,Job.ticket,before]

def write (q : Pf) := batch .expand send (nodes q) ([q],[])
def read (l : List Op) := batch .output receive l.length ([],l)

theorem printed (q : Pf) :
    ∃ l : List Op, l.length = nodes q ∧
      Paid 1 (write q) ([],l) ∧ events (write q) = List.replicate (nodes q) .expand ∧
      Paid 1 (read l) ([q],[]) ∧ events (read l) = List.replicate (nodes q) .output := by
  have e := walk (nodes q) ([q],[]) (by simp [weight])
  generalize r : power send (nodes q) ([q],[]) = s at e
  obtain ⟨p,l⟩ := s
  have a : p = [] := e.1
  subst p
  have b : l.length = nodes q := by simpa using e.2.1
  have w := paid .expand send (nodes q) ([q],[])
  rw [r] at w
  have u := paid .output receive (nodes q) ([],l)
  rw [e.2.2] at u
  exact ⟨l,b,w.1,w.2,by rw [read,b]; exact u.1,by rw [read,b]; exact u.2⟩

#print axioms printed

end Spool

end Reserve

end StockSponsor.Live.WOEditor
