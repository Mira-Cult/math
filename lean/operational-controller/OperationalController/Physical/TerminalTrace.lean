import OperationalController.Physical.DeterministicTrace
import OperationalCommon.WOTerminal.StockSponsorLiveWOTerminalTotal

/-! Exact executable all-stream replay of the existing paid terminal
editor, including its handoff, arithmetic workshop and proof install.
The counted primitives are the existing Terminal.advance transitions,
not arbitrary uncharged computations inside a transition. -/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Physical.Terminal
open Aperture
open Aperture.Bridge (test)
open Aperture.Graded (prefixOf)
open Aperture.Graded.Wide (literal)
open StockSponsor.Graph (Legal)
open StockSponsor.Live.WOEditor
open StockSponsor.Live.WOEditor.Direct
open StockSponsor.Live.WOEditor.Direct.Terminal
open Deterministic
open Z3Source
variable {k : Nat} {s : Source k} {o : Descent.Stream}

def start (s : Source k) : State s :=
  .reader ⟨Machine.initial _ _,[]⟩

theorem state_eq (s : Source k) (o : Descent.Stream) (n : Nat) :
    stateAt (advance s o) (start s) n = state s o n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stateAt,ih,state]

theorem accessible (s : Source k) (o : Descent.Stream) :
    Acc (Rel (advance s o)) (start s) := by
  obtain ⟨_,_,_,_,l,r⟩ := StockSponsor.Live.WOEditor.Direct.Terminal.total s o
  exact acc_of_end ((state_eq s o (l+1)).trans r.ended)

def runTrace (s : Source k) (o : Descent.Stream) : Trace (State s) :=
  follow (advance s o) ⟨start s,accessible s o⟩

theorem replay (s : Source k) (o : Descent.Stream) :
    Replay (advance s o) (start s) (runTrace s o).log (runTrace s o).terminal ∧
    advance s o (runTrace s o).terminal = none :=
  follow_exact (advance s o) ⟨start s,accessible s o⟩

variable {m n l : Nat} {x : Machine.SampleOf s.reader} {q : Pf}

theorem exactTrace (r : Result s o m x n q l) :
    (runTrace s o).log.length = l ∧
      (runTrace s o).terminal =
        .work x (.done (some (q,installed s x.saved.reverse q))) := by
  apply follow_length
  · exact (state_eq s o l).trans r.finalState
  · rfl

theorem exactCost (r : Result s o m x n q l) :
    (runTrace s o).log.length = m+1 + amount s (o n) (o (n+1)) q :=
  (exactTrace r).1.trans r.length

theorem paidRow {u v : State s} (h : (u,v) ∈ (runTrace s o).log) :
    Legal (priceOf s u) ∧ Legal (priceOf s v) ∧
      test literal (priceOf s v) (priceOf s u) = 1 ∧
      correct s (picture s u) ∧ correct s (picture s v) ∧
      Update s (picture s u) (picture s v) := by
  obtain ⟨j,hu,hv⟩ := (replay s o).1.member_reached h
  exact pay ((state_eq s o j).symm.trans hu) ((state_eq s o (j+1)).symm.trans hv)

theorem installedOutput (r : Result s o m x n q l) :
    outputAt (runTrace s o).terminal = some (q,installed s (prefixOf (n+2) o) q) ∧
    correct s (installed s (prefixOf (n+2) o) q) ∧
    infer (context k) q = some (Cursor.goal s.code (.edge n (o n) (o (n+1)))) := by
  obtain ⟨a,_,b,c⟩ := r.exactOutput
  rw [r.finalState,Option.bind_some] at a
  rw [(exactTrace r).2]
  exact ⟨a,b,c⟩

theorem allStreams (s : Source k) (o : Descent.Stream) :
    ∃ m x n q l, Result s o m x n q l ∧
      (runTrace s o).log.length = m+1 + amount s (o n) (o (n+1)) q ∧
      outputAt (runTrace s o).terminal = some (q,installed s (prefixOf (n+2) o) q) ∧
      correct s (installed s (prefixOf (n+2) o) q) ∧
      infer (context k) q = some (Cursor.goal s.code (.edge n (o n) (o (n+1)))) := by
  obtain ⟨m,x,n,q,l,r⟩ := StockSponsor.Live.WOEditor.Direct.Terminal.total s o
  exact ⟨m,x,n,q,l,r,exactCost r,installedOutput r⟩

#print axioms runTrace
#print axioms exactTrace
#print axioms exactCost
#print axioms paidRow
#print axioms installedOutput
#print axioms allStreams
end StockSponsor.Live.Gentzen.Physical.Terminal
