import OperationalCommon.WOProduce.StockSponsorLiveWOProduce
import OperationalCommon.WOTuple.StockSponsorLiveWOTuple


/-!
**Search terms** · paid primitive program composition | ordered tuple evaluation,
then one execution of the outer term, then assembly using just their answers.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)


namespace Reserve
open Graph (GState GBox GOp follow follow_append)
open KB (Word before)
variable {g d n i j a h : Nat} {l : List GBox} {x y : GBox} {r w : Word}

namespace Workshop
open Tile
open Job (Paid seq emit paidEmit)
open Bridge (cons)
variable {m : Nat} {xs : Fin m → Nat} {p : PR n} {q : Fin n → PR m}
  {b : PR m} {f : PR (m+2)}

abbrev Worker {n : Nat} (p : PR n) := (xs : Fin n → Nat) → Job (Answer p xs)

def Runs (h : Nat) (w : Worker p) := ∀ xs, Paid h (w xs) (engine p xs)

def values (u : ∀ i, Answer (q i) xs) := fun i => (u i).value

def assemble (u : ∀ i, Answer (q i) xs) (r : Answer p (values u)) :
    Answer (.comp p q) xs :=
  ⟨r.value,compose (ys := values u) (fun i => (u i).bound) r.bound,
    r.correct.trans (congrArg (PR.eval p) (funext fun i => (u i).correct))⟩

def complete (w : Worker p) (u : ∀ i, Answer (q i) xs) : Job (Answer (.comp p q) xs) :=
  seq (w (values u)) fun r => Job.emit .apply fun _ => assemble u r

def application (w : Worker p) (v : ∀ i, Worker (q i)) : Worker (.comp p q) :=
  fun ys => seq (Job.gather n (fun i => Answer (q i) ys) (fun i => v i ys))
    (complete (q := q) (xs := ys) w)

theorem ready {w : Worker p} (a : Runs h w) (u : ∀ i, Answer (q i) xs) :
    Paid (h+1) (complete w u) (combine u (engine p)) := by
  unfold complete
  apply Paid.seq (a _)
  exact paidEmit h .apply _

theorem applied {w : Worker p} {v : ∀ i, Worker (q i)} (a : Runs h w)
    (u : ∀ i, Runs h (v i)) : Runs (h+2) (application w v) := by
  intro ys
  rw [application,engine]
  exact Paid.seq (Job.paidGather _ _ _ (fun i => u i ys)).1 (ready a _)

#print axioms applied

end Workshop

end Reserve

end StockSponsor.Live.WOEditor
