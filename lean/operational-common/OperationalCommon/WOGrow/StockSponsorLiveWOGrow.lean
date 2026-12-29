import OperationalCommon.WOApply.StockSponsorLiveWOApply
import OperationalCommon.WOIterate.StockSponsorLiveWOIterate


/-!
**Search terms** · paid primitive recursion | one new invocation per successor,
separately paid tape insertion, with a single counter chosen on entry.
Return exactly the recorded tape used by the finite proof generator.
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

def changeRow (step : Worker f) (i : Nat) (t : Tape b f xs i) : Job (Tape b f xs (i+1)) :=
  seq (step (args xs i (t.values i))) fun a => Job.emit .row fun _ => snoc t a

def start (f : PR (m+2)) (base : Worker b) (xs : Fin m → Nat) : Job (Tape b f xs 0) :=
  seq (base xs) fun a => Job.emit .beginRows fun _ => Tile.first f a

def grow (step : Worker f) (l : Nat) (t : Tape b f xs 0) : Job (Tape b f xs l) :=
  Job.loop (D := Tape b f xs) (changeRow step) l l 0 (Nat.zero_add l) t

theorem started {base : Worker b} (f : PR (m+2)) (a : Runs h base) (xs : Fin m → Nat) :
    Paid (h+1) (start f base xs) (Tile.first f (engine b xs)) := by
  unfold start
  apply Paid.seq (a xs)
  exact paidEmit _ _ _

theorem changed {step : Worker f} (u : Runs h step) (t : Tape b f xs i) :
    Paid (h+1) (changeRow step i t) (snoc t (engine f (args xs i (t.values i)))) := by
  unfold changeRow
  apply Paid.seq (u _)
  exact paidEmit _ _ _

theorem grown {step : Worker f} (u : Runs h step) (l : Nat) (a : Answer b xs) :
    Paid (h+2) (grow step l (Tile.first f a)) (runRows a (engine f) l) := by
  have e (i : Nat) (_ : i < l) :
      Paid (h+1) (changeRow step i (runRows a (engine f) i))
        (runRows a (engine f) (i+1)) := by
    rw [runRows]
    exact changed u _
  exact (Job.paidLoop _ _ l e l 0 (Nat.zero_add l)).1

#print axioms grown

end Workshop

end Reserve

end StockSponsor.Live.WOEditor
