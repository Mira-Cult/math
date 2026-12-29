import OperationalCommon.WOReplace.StockSponsorLiveWOReplaceGround

/-!
**Search terms** · charge the actual last insertion at its stored path | job outcome
contains both the returned finite proof and the installed mixed proof.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Tier.Source
open StockInferVisitBound (nodes)
open StockTheoryLeafEnvelope (Root)
open StockIndexedSourceScopedRoute (lookupScope)

namespace Direct

variable {k : Nat} {s : Source k} {c : Cursor}
open Aperture.Graded (prefixOf)
open Aperture.Graded.Wide (literal)
open StockSponsor.Graph (Legal)
open Machine (online SampleOf answer site price charge body)
variable {o : Descent.Stream} {m : Nat} {x y : SampleOf s.reader}

namespace Terminal
open Reserve (Event Job)

open Reserve.Job (Paid events tick)
variable {n a b : Nat} {w : Z3Source.Site} {q : Pf} {u v : Mixed} {t : Z3Source.Seq}

open Reserve.Workshop (launch budget)

abbrev Duty := Job (Option (Pf × Mixed))

def mount (s : Source k) (w : Z3Source.Site) (q : Option Pf) : Duty :=
  Job.emit .install fun _ => q.map fun r => (r,installed s w r)

def prepare (s : Source k) (w : Z3Source.Site) (n a b : Nat) :=
  Job.seq (launch s.code n a b) (mount s w)

def depth (s : Source k) := budget s.code+1

def mark (s : Source k) (j : Duty) := Job.price (k-2) (depth s) j

theorem initial (s : Source k) (w : Z3Source.Site) (n a b : Nat) :
    mark s (prepare s w n a b) = Reserve.mark (k-2) (depth s+1) [1,1] := rfl

theorem Replaces.funded (h : Replaces s w n a b q u) :
    Paid (depth s) (prepare s w n a b) (some (q,installed s w q)) := by
  refine (Reserve.Workshop.funded s.code n a b).seq (k := mount s w) ?_
  rw [h.computed]
  exact Job.paidEmit _ _ _

theorem Replaces.cost (h : Replaces s w n a b q u) :
    events (prepare s w n a b) = events (launch s.code n a b) ++ [.install] ∧
    (events (prepare s w n a b)).length =
      (events (Reserve.Workshop.compile s.code (Tile.input a b))).length + 4 + 2 * nodes q := by
  have e := Reserve.Workshop.funded s.code n a b
  have l : Paid 0 (mount s w (Tile.emitProof s.code n a b)) _ := Job.paidEmit _ _ _
  rw [prepare,e.eventsSeq l,mount,Job.eventsEmit]
  exact ⟨rfl,by rw [List.length_append,Reserve.Workshop.exactSize h.computed]; simp; omega⟩

theorem room (i : Target.Input k) : 2 < Machine.width i := by
  rw [Machine.width,←Target.widthEq,Tier.guardFor]
  omega

theorem underReader (s : Source k) (x : SampleOf s.reader)
    (l : Legal (price s.reader x.core)) (n a b : Nat) :
    test literal (mark s (prepare s x.saved.reverse n a b)) (price s.reader x.core) = 1 := by
  rw [initial]
  exact Reserve.below (by simp [depth]) (room _) l

#print axioms Replaces.funded
#print axioms Replaces.cost
#print axioms underReader

end Terminal

end Direct

end StockSponsor.Live.WOEditor
