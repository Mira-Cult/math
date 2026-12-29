import OperationalCommon.WOTerminal.StockSponsorLiveWOTerminalStep

/-!
**Search terms** · all oracle streams | from the original proof through the last
checked finite insertion, with exact event count and no additional queries.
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

variable {j j' : Duty} {u' v' : State s}

theorem finish {r : Option (Pf × Mixed)} (p : Paid (depth s) j r)
    (e : state s o m = some (.work x j)) :
    state s o (m+(events j).length) = some (.work x (.done r)) := by
  induction p generalizing m with
  | done => exact e
  | due a b c ih =>
    rw [events,List.length_cons,show ∀ n, m+(n+1) = m+1+n from fun n => by omega]
    apply ih
    rw [state,e]
    rfl

theorem endNext {r : Option (Pf × Mixed)} (e : state s o m = some (.work x (.done r))) :
    state s o (m+1) = none := by rw [state,e]; rfl

theorem afterNone {l : Nat} (e : state s o m = none) (h : m ≤ l) : state s o l = none := by
  induction h with
  | refl => exact e
  | step _ ih => rw [state,ih]; rfl

theorem covered {l : Nat} (e : state s o m = some u') (h : l ≤ m) :
    ∃ v, state s o l = some v := by
  cases r : state s o l with
  | none => rw [afterNone r h] at e; contradiction
  | some v => exact ⟨v,rfl⟩

def amount (s : Source k) (a b : Nat) (q : Pf) :=
  (events (Reserve.Workshop.compile s.code (Tile.input a b))).length + 4 + 2*nodes q

structure Result (s : Source k) (o : Descent.Stream) (m : Nat) (x : SampleOf s.reader)
    (n : Nat) (q : Pf) (l : Nat) : Prop where
  raw : run s o m = some x
  boundary : AtEnd s o x n q
  duty : state s o (m+1) = some (.work x (prepare s x.saved.reverse n (o n) (o (n+1))))
  length : l = m+1 + amount s (o n) (o (n+1)) q
  finalState : state s o l = some (.work x (.done (some (q,installed s x.saved.reverse q))))
  ended : state s o (l+1) = none
  entire : ∀ i, i ≤ l → ∃ v, state s o i = some v

theorem assemble (h : run s o m = some x) (e : AtEnd s o x n q) :
    ∃ l, Result s o m x n q l := by
  have a := enter h e.out
  have b := finish e.install.funded a
  refine ⟨_,h,e,a,?_,b,endNext b,fun _ j => covered b j⟩
  rw [e.install.cost.2,amount]

theorem total (s : Source k) (o : Descent.Stream) :
    ∃ m x n q l, Result s o m x n q l := by
  obtain ⟨m,x,n,a,r,_⟩ := Direct.total s o
  obtain ⟨i,q,e⟩ := terminal a r
  exact ⟨m,x,i,q,assemble a e⟩

theorem Result.exactOutput {l : Nat} (r : Result s o m x n q l) :
    (state s o l).bind outputAt = some (q,installed s (prefixOf (n+2) o) q) ∧
    Mixed.selected (installed s (prefixOf (n+2) o) q) (prefixOf (n+2) o) = some (.stock q) ∧
    correct s (installed s (prefixOf (n+2) o) q) ∧
    infer (context k) q = some (Cursor.goal s.code (.edge n (o n) (o (n+1)))) := by
  rw [←r.boundary.exactPath,r.finalState]
  exact ⟨rfl,r.boundary.install.site.2.1,r.boundary.install.after,r.boundary.install.checked⟩

#print axioms total
#print axioms Result.exactOutput

end Terminal

end Direct

end StockSponsor.Live.WOEditor
