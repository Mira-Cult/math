import OperationalCommon.WOGrow.StockSponsorLiveWOGrow


/-!
**Search terms** · defer comprehension and universal closure until the paid tape
returns. Assembly receives the tape itself without a recursive evaluator.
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

def tail (zs : Fin (m+1) → Nat) := fun i : Fin m => zs i.succ

def sealedAnswer (zs : Fin (m+1) → Nat) (t : Tape b f (tail zs) (zs 0)) :
    Answer (.recN b f) zs := by
  have e : cons (zs 0) (tail zs) = zs := by funext i; cases i using Fin.cases <;> rfl
  exact ⟨t.values (zs 0),cast (congrArg (fun w => Pin (.recN b f) w (t.values (zs 0))) e)
    (recPin t.base t.rows),t.last.trans (congrArg (PR.eval (.recN b f)) e)⟩

def collect (step : Worker f) (zs : Fin (m+1) → Nat) (t : Tape b f (tail zs) 0) :
    Job (Answer (.recN b f) zs) :=
  seq (grow step (zs 0) t) fun r => Job.emit .seal fun _ => sealedAnswer zs r

def rows (base : Worker b) (step : Worker f) : Worker (.recN b f) :=
  fun zs => seq (start f base (tail zs)) (collect step zs)

theorem collected {step : Worker f} (u : Runs h step) (b : PR m)
    (zs : Fin (m+1) → Nat) :
    Paid (h+3) (collect step zs (Tile.first f (engine b (tail zs))))
      (engine (.recN b f) zs) := by
  unfold collect
  apply Paid.seq (grown u _ _)
  rw [engine]
  exact paidEmit _ _ _

theorem computed {base : Worker b} {step : Worker f} (a : Runs h base) (u : Runs h step) :
    Runs (h+4) (rows base step) := by
  intro zs
  rw [rows]
  exact Paid.seq ((started f a _).more (show h+1 ≤ h+3 by omega)) (collected u _ zs)

#print axioms computed

end Workshop

end Reserve

end StockSponsor.Live.WOEditor
