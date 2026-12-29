import OperationalCommon.WOSeal.StockSponsorLiveWOSeal


/-!
**Search terms** · compile arbitrary primitive recursive syntax to delayed proof jobs |
static depth by syntax alone, paid output equal to Tile.engine at all inputs.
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

def depth : {n : Nat} → PR n → Nat
  | _,.zero => 0
  | _,.succ => 0
  | _,.proj _ => 0
  | _,.comp p q => max (depth p) (Job.high _ fun i => depth (q i)) + 2
  | _,.recN b f => max (depth b) (depth f) + 4

def compile : {n : Nat} → (p : PR n) → Worker p
  | _,.zero => fun xs => Job.emit .basic fun _ => ⟨0,Tile.zero xs,rfl⟩
  | _,.succ => fun xs => Job.emit .basic fun _ => ⟨xs 0+1,Tile.succ xs,rfl⟩
  | _,.proj i => fun xs => Job.emit .basic fun _ => ⟨xs i,Tile.proj xs i,rfl⟩
  | _,.comp p q => application (compile p) fun i => compile (q i)
  | _,.recN b f => rows (compile b) (compile f)

theorem Runs.more {x : Worker p} (a : Runs h x) (l : h ≤ i) : Runs i x :=
  fun xs => (a xs).more l

theorem covers (p : PR n) : Runs (depth p) (compile p) := by
  induction p with
  | zero => intro xs; rw [compile,engine]; exact paidEmit _ _ _
  | succ => intro xs; rw [compile,engine]; exact paidEmit _ _ _
  | proj i => intro xs; rw [compile,engine]; exact paidEmit _ _ _
  | comp p q ih jq =>
    rw [compile,depth]
    exact applied (ih.more (Nat.le_max_left _ _))
      (fun i => (jq i).more (Nat.le_trans (Job.leHigh (fun j => depth (q j)) i) (Nat.le_max_right _ _)))
  | recN b f ih jh =>
    rw [compile,depth]
    exact computed (ih.more (Nat.le_max_left _ _)) (jh.more (Nat.le_max_right _ _))

#print axioms compile
#print axioms covers

end Workshop

end Reserve

end StockSponsor.Live.WOEditor
