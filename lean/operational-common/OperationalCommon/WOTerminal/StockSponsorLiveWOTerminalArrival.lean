import OperationalCommon.WOTerminal.StockSponsorLiveWOTerminalJob

/-!
**Search terms** · identify arrival from the real Stock reader state | exact prefix,
failed consecutive pair and source path at every terminal occurrence.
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

theorem stop {g d : Nat} {z : Machine.Frame g d} (h : answer z = some (n,a,b))
    (l : Graded.Raw.Body g d) (o : Descent.Stream) :
    Machine.frame l z o = none ∧ site z = none := by
  obtain ⟨r,c,w⟩ := z
  cases r with
  | blocked => contradiction
  | run v k =>
    cases k with
    | nil => exact ⟨rfl,rfl⟩
    | cons => contradiction

theorem stopped (h : run s o m = some x) (e : answer x.core = some (n,a,b)) :
    run s o (m+1) = none := by
  have z := (Machine.availableAt (i := s.reader) h).1
  unfold run
  rw [Machine.onlineExact,Machine.walk,show Machine.walk _ _ m = _ from z]
  simp only [Option.bind_some,(stop e _ _).1,Option.map_none]

theorem witnessed (s : Source k) {x : SampleOf s.reader} (e : answer x.core = some (n,a,b)) :
    view s x = plug s .start x.saved.reverse (.witness n a b) := by
  simp [view,(stop e (body s.reader) (fun _ => 0)).2,e]

structure AtEnd (s : Source k) (o : Descent.Stream) (x : SampleOf s.reader)
    (n : Nat) (q : Pf) : Prop where
  out : answer x.core = some (n,o n,o (n+1))
  bad : Failure.Bad (test s.code) o n
  exactPath : x.saved.reverse = prefixOf (n+2) o
  install : Replaces s x.saved.reverse n (o n) (o (n+1)) q (view s x)

theorem terminal (h : run s o m = some x) (r : run s o (m+1) = none) :
    ∃ n q, AtEnd s o x n q := by
  obtain ⟨t,v,_⟩ := Machine.availableAt (i := s.reader) h
  have z := Machine.walked s.level (i := s.reader) t
  have stop : Machine.frame (body s.reader) x.core o = none := by
    unfold run at r
    rw [Machine.onlineExact,Machine.walk,show Machine.walk _ _ m = _ from t] at r
    exact Option.map_eq_none_iff.mp r
  obtain ⟨n,e,l,_,w,_⟩ := z.closes stop
  have y := witnessed s e
  obtain ⟨q,u⟩ := replace (w := x.saved.reverse) (s := s) (n := n) (by rw [←y]; exact checked h) l.2
  exact ⟨n,q,e,l,v.trans w,y.symm ▸ u⟩

theorem rawLegal (h : run s o m = some x) : Legal (price s.reader x.core) :=
  Graph.live (Machine.walked s.level (i := s.reader) (Machine.availableAt (i := s.reader) h).1).hit

#print axioms terminal

end Terminal

end Direct

end StockSponsor.Live.WOEditor
