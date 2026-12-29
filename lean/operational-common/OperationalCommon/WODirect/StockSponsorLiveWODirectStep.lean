import OperationalCommon.WOExchange.StockSponsorLiveWOExchange
import OperationalCommon.WOReach.StockSponsorLiveWOReach


/-!
**Search terms** · stand-alone source renderer and chronological descent
at the literal open Stock proof. The only executable data are the
original source and the online state, including the saved answers.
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

def view (s : Source k) (z : SampleOf s.reader) : Mixed :=
  let w := z.saved.reverse
  let c := Mixed.focus .start w
  if (site z.core).isSome then plug s .start w (waiting s c)
  else match answer z.core with
    | some (n,a,b) => plug s .start w (.witness n a b)
    | none => plug s .start w (pending s c)

def run (s : Source k) := online (body s.reader)

def correct (s : Source k) (p : Mixed) := Check s p (Cursor.goal s.code .start)

theorem start (s : Source k) (o : Descent.Stream) :
    (run s o 0).map (view s) = some (.stock s.proof) := rfl

theorem simulated (s : Source k) (x : SampleOf s.reader) :
    send s (Machine.snapshot s.reader x) = view s x := by
  unfold view Machine.snapshot
  simp only
  split
  · exact (zipper _ _ _ _).trans (by rw [wait])
  · unfold Machine.render
    cases answer x.core with
    | none => unfold Mixed.openAt; rw [zipper,base]
    | some v =>
      obtain ⟨n,a,z⟩ := v
      rw [zipper,send]

inductive Steps (s : Source k) : Mixed → Mixed → Nat → Prop where
  | refl {u} : correct s u → Steps s u u 0
  | cons {u v t n} : correct s u → Edit s u v → Steps s v t n → Steps s u t (n+1)

variable {u v : Mixed} {n : Nat}

theorem transfer (h : Machine.Path s.reader u v n) :
    Steps s (send s u) (send s v) n := by
  induction h with
  | refl a => exact .refl (proof a)
  | cons a e _ ih => exact .cons (proof a) (action e) ih

theorem Steps.checked (h : Steps s u v n) : correct s u ∧ correct s v := by
  induction h with
  | refl a => exact ⟨a,a⟩
  | cons a _ _ ih => exact ⟨a,ih.2⟩

theorem checked (e : run s o m = some x) : correct s (view s x) := by
  rw [←simulated]
  apply proof
  unfold run at e
  rw [Machine.onlineExact] at e
  obtain ⟨z,w,rfl⟩ := Option.map_eq_some_iff.mp e
  rw [Machine.frontExact]
  exact (Machine.enter (Machine.walked s.level (i := s.reader) w)).checked.2

theorem step (a : run s o m = some x) (b : run s o (m+1) = some y) :
    Legal (price s.reader x.core) ∧ Legal (price s.reader y.core) ∧
    test literal (price s.reader y.core) (price s.reader x.core) = 1 ∧
    correct s (view s x) ∧ correct s (view s y) ∧
    ((view s x = view s y ∧ charge x.core y.core = 0) ∨
      (Edit s (view s x) (view s y) ∧ view s x ≠ view s y ∧ charge x.core y.core = 1)) := by
  obtain ⟨l,u,f,t,p⟩ := Machine.logStep (i := s.reader) s.level a b
  refine ⟨l,u,f,checked a,checked b,?_⟩
  rw [←simulated,←simulated]
  rcases Machine.precise p t with ⟨e,r⟩|⟨e,_,r⟩
  · exact .inl ⟨congrArg _ e,r⟩
  · exact .inr ⟨action e,changed (action e),r⟩

theorem see {w : Z3Source.Site} (s : Source k) (h : Mixed.selected u w = some v) :
    Mixed.selected (send s u) w = some (send s v) := by
  induction w generalizing u with
  | nil =>
    rw [Mixed.selected] at h
    cases h
    rw [Mixed.selected]
  | cons j w ih =>
    cases u with
    | spine _ p =>
      cases p with
      | omegaL _ f =>
        rw [Mixed.selected] at h
        rw [send,send,Mixed.selected]
        exact ih h
      | _ => contradiction
    | _ => contradiction

theorem total (s : Source k) (o : Descent.Stream) :
    ∃ m z n, run s o m = some z ∧ run s o (m+1) = none ∧
      Legal (price s.reader z.core) ∧ answer z.core = some (n,o n,o (n+1)) ∧
      Failure.Bad (test s.code) o n ∧ z.saved.reverse = prefixOf (n+2) o ∧
      Retire s n (o n) (o (n+1)) ∧
      Mixed.selected (view s z) z.saved.reverse = some (.witness n (o n) (o (n+1))) ∧
      Steps s (.stock s.proof) (view s z) (2*(n+2)+1) := by
  obtain ⟨m,z,n,a,b,l,e,h,f,q,w,p⟩ := Machine.total s.level s.reader o
  refine ⟨m,z,n,a,b,l,e,h,f,⟨startCopy _ _,q.bad,Normal.witness s.level _ _ _ _ q.bad,q.after⟩,?_⟩
  rw [←simulated]
  have v := transfer (s := s) p
  rw [base] at v
  exact ⟨see s w,v⟩

#print axioms step
#print axioms start
#print axioms total

end Direct

end StockSponsor.Live.WOEditor
