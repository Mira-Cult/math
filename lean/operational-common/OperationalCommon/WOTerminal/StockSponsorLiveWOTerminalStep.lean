import OperationalCommon.WOTerminal.StockSponsorLiveWOTerminalControl

/-!
**Search terms** · single literal price per physical state including output | unchanged
reader phase, handoff strictly below it, every private calculation paid,
last physical step writes precisely the certified proof at the saved site.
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

def Update (s : Source k) (u v : Mixed) :=
  u = v ∨ Edit s u v ∨ ∃ w n a b q, Replaces s w n a b q u ∧ v = installed s w q

def Spends (s : Source k) (o : Descent.Stream) (u v : State s) :=
  Valid s o v ∧ test literal (priceOf s v) (priceOf s u) = 1 ∧
    Update s (picture s u) (picture s v)

theorem continuing (h : run s o m = some x) (r : run s o (m+1) = some y) :
    Spends s o (.reader x) (.reader y) := by
  obtain ⟨_,_,l,_,_,e⟩ := Direct.step h r
  refine ⟨.reader r,l,?_⟩
  rcases e with e|e
  · exact .inl e.1
  · exact .inr (.inl e.1)

theorem handoff (h : run s o m = some x) (e : AtEnd s o x n q) :
    Spends s o (.reader x) (.work x (prepare s x.saved.reverse n (o n) (o (n+1)))) := by
  refine ⟨.work h e e.install.funded,underReader s x (rawLegal h) _ _ _,.inl rfl⟩

theorem spendsReader (h : run s o m = some x) (d : advance s o (.reader x) = some v') :
    Spends s o (.reader x) v' := by
  cases a : answer x.core with
  | none =>
    rw [advance,a] at d
    obtain ⟨y,t,rfl⟩ := Option.map_eq_some_iff.mp d
    apply continuing h
    unfold run at h ⊢
    rw [Machine.online,h]
    exact t
  | some r =>
    obtain ⟨n,x₀,y₀⟩ := r
    obtain ⟨j,q,e⟩ := terminal h (stopped h a)
    rw [advance,e.out] at d
    cases d
    exact handoff h e

theorem spendsWork (h : run s o m = some x) (e : AtEnd s o x n q)
    (p : Paid (depth s) j (some (q,installed s x.saved.reverse q)))
    (a : advance s o (.work x j) = some v') : Spends s o (.work x j) v' := by
  rw [advance] at a
  obtain ⟨⟨l,t⟩,d,rfl⟩ := Option.map_eq_some_iff.mp a
  obtain ⟨b,_,c⟩ := p.step d (k-2)
  refine ⟨.work h e b,c,?_⟩
  have y : picture s (.work x j) = view s x := by
    cases j with
    | done => contradiction
    | due => rfl
  rw [y]
  cases b with
  | due => exact .inl rfl
  | done => exact .inr (.inr ⟨_,_,_,_,_,e.install,rfl⟩)

theorem Valid.spends (h : Valid s o u') (e : advance s o u' = some v') : Spends s o u' v' := by
  cases h with
  | reader r => exact spendsReader r e
  | work z t p => exact spendsWork z t p e

theorem reached (h : state s o m = some u') : Valid s o u' := by
  induction m generalizing u' with
  | zero => cases h; exact .reader (m := 0) rfl
  | succ m ih =>
    rw [state,Option.bind_eq_some_iff] at h
    obtain ⟨r,t,e⟩ := h
    exact ((ih t).spends e).1

theorem pay (a : state s o m = some u') (b : state s o (m+1) = some v') :
    Legal (priceOf s u') ∧ Legal (priceOf s v') ∧
    test literal (priceOf s v') (priceOf s u') = 1 ∧
    correct s (picture s u') ∧ correct s (picture s v') ∧ Update s (picture s u') (picture s v') := by
  rw [state,a,Option.bind_some] at b
  have r := reached a
  obtain ⟨z,d,q⟩ := r.spends b
  exact ⟨r.legal,z.legal,d,r.checked,z.checked,q⟩

#print axioms pay

end Terminal

end Direct

end StockSponsor.Live.WOEditor
