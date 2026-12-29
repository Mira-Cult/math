import OperationalCommon.WOTerminal.StockSponsorLiveWOTerminalArrival

/-!
**Search terms** · executable two-phase editor | the original reader through its own
stop, then strictly subordinate terminal tasks without further oracle access.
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

inductive Mode (X : Type) where
  | reader (x : X)
  | work (x : X) (job : Duty)

abbrev State (s : Source k) := Mode (SampleOf s.reader)

def advance (s : Source k) (o : Descent.Stream) : State s → Option (State s)
  | .reader x =>
    match answer x.core with
    | none => (Machine.reply o (Machine.request (body s.reader) x)).map Mode.reader
    | some (n,a,b) => some (.work x (prepare s x.saved.reverse n a b))
  | .work x j => (tick j).map fun p => .work x p.2

def state (s : Source k) (o : Descent.Stream) : Nat → Option (State s)
  | 0 => some (.reader ⟨Machine.initial _ _,[]⟩)
  | m+1 => (state s o m).bind (advance s o)

def priceOf (s : Source k) : State s → Nat
  | .reader x => price s.reader x.core
  | .work _ j => mark s j

def picture (s : Source k) : State s → Mixed
  | .reader x => view s x
  | .work _ (.done (some (_,t))) => t
  | .work x _ => view s x

def outputAt : State s → Option (Pf × Mixed)
  | .work _ (.done q) => q
  | _ => none

theorem first (s : Source k) (o : Descent.Stream) :
    (state s o 0).map (picture s) = some (.stock s.proof) := rfl

theorem same (h : run s o m = some x) :
    state s o m = some (.reader x) := by
  induction m generalizing x with
  | zero => cases h; rfl
  | succ m ih =>
    have r := h
    unfold run at r
    rw [Machine.online,Option.bind_eq_some_iff] at r
    obtain ⟨y,e,d⟩ := r
    have a : answer y.core = none := by
      cases j : answer y.core with
      | none => rfl
      | some w =>
        obtain ⟨n,a,b⟩ := w
        rw [stopped (s := s) e j] at h
        contradiction
    rw [state,ih e,Option.bind_some,advance,a]
    exact congrArg (Option.map Mode.reader) d

theorem enter (h : run s o m = some x) (e : answer x.core = some (n,a,b)) :
    state s o (m+1) = some (.work x (prepare s x.saved.reverse n a b)) := by
  rw [state,same h,Option.bind_some,advance,e]

variable {j : Duty} {u' v' : State s}

inductive Valid (s : Source k) (o : Descent.Stream) : State s → Prop where
  | reader {m : Nat} {x : SampleOf s.reader} : run s o m = some x → Valid s o (.reader x)
  | work {m n : Nat} {x : SampleOf s.reader} {q : Pf} {j : Duty} : run s o m = some x → AtEnd s o x n q →
      Paid (depth s) j (some (q,installed s x.saved.reverse q)) → Valid s o (.work x j)

theorem Valid.legal (h : Valid s o u') : Legal (priceOf s u') := by
  cases h with
  | reader a => exact rawLegal a
  | work _ _ a => exact a.legal _

theorem Valid.checked (h : Valid s o u') : correct s (picture s u') := by
  cases h with
  | reader a => exact Direct.checked a
  | work _ h p =>
    cases p with
    | done => exact h.install.after
    | due => exact h.install.before

#print axioms same
#print axioms Valid.checked

end Terminal

end Direct

end StockSponsor.Live.WOEditor
