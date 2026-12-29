import OperationalCommon.WODirect.StockSponsorLiveWODirect


/-!
**Search terms** · proof of simulation by replacing the old analytic application
cut with the supplied open proof. These definitions are used in the
simulation proof only. The new operator need never form that cut.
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

/-- Commute the replacement with the structural transports that
retain the original Stock proof in a pending port or suspension. -/
def exchange (s : Source k) : Pf → Pf
  | .wkL a p => .wkL a (exchange s p)
  | .unfocusL j p => .unfocusL j (exchange s p)
  | .cut a l r => if Pf.cut a l r = knot s.reader then s.proof else .cut a l r
  | p => p

def send (s : Source k) : Mixed → Mixed
  | .stock p => .stock (exchange s p)
  | .witness n x y => .witness n x y
  | .spine c p => .spine c (send s p)
  | .omegaL c f => .omegaL c (fun j => send s (f j))

theorem exchangeSame (s : Source k) (p : Pf) :
    infer (context k) (exchange s p) = infer (context k) p := by
  induction p with
  | wkL a p ih | unfocusL a p ih => simp only [exchange,infer,ih]
  | cut a l r _ _ =>
    rw [exchange]
    split
    · rename_i e
      rw [e,knotOK s.level]
      exact s.checked
    · rfl
  | _ => rfl

theorem pivot (s : Source k) : exchange s (knot s.reader) = s.proof := by
  unfold knot
  rw [exchange]
  exact ite_eq_left rfl

theorem base (s : Source k) (c : Cursor) :
    send s (Mixed.pending s.reader c) = pending s c := by
  cases c <;> simp only [send,Mixed.pending,Cursor.pending,pending,live,Cursor.trim,retain,
    Cursor.retain,exchange,pivot]

theorem wait (s : Source k) (c : Cursor) :
    send s (Mixed.waiting s.reader c) = waiting s c := by
  cases c <;> simp only [send,Mixed.waiting,Cursor.suspend,waiting,hold,retain,
    Cursor.retain,exchange,pivot]

theorem splice (s : Source k) (c : Cursor) :
    send s (Mixed.renew s.reader c) = family s c := by
  simp only [Mixed.renew,Mixed.family,send,base,family]

theorem layer (s : Source k) (c : Cursor) (j : Nat) (t : Mixed) :
    send s (Mixed.layer s.reader c j t) = leg s c j (send s t) := by
  simp only [Mixed.layer,send,leg,Mixed.choose]
  congr 2
  funext n
  split
  · rfl
  · exact base _ _

theorem zipper (s : Source k) (c : Cursor) (w : Z3Source.Site) (t : Mixed) :
    send s (Mixed.plug s.reader c w t) = plug s c w (send s t) := by
  induction w generalizing c with
  | nil => rfl
  | cons j w ih => rw [Mixed.plug,plug,layer,ih]

theorem proof {t : Mixed} {z : Z3Source.Seq} (h : Mixed.Typed s.reader t z) :
    Check s (send s t) z := by
  induction h with
  | stock h => exact .stock ((exchangeSame _ _).trans h)
  | witness a => exact .witness a.bad
  | spine a _ ih => exact .spine a.productive ih
  | omegaL a _ ih => exact .omegaL a.productive ih

theorem action {t u : Mixed} (h : Mixed.Edit s.reader t u) : Edit s (send s t) (send s u) := by
  induction h with
  | expose a => rw [base,wait]; exact .expose (openedAt a.productive)
  | replace a => rw [wait,splice]; exact .replace (openedAt a.productive)
  | finish a =>
    rw [base,send]
    exact .finish ⟨startCopy _ _,a.bad,Normal.witness s.level _ _ _ _ a.bad,a.after⟩
  | under a _ ih => rw [layer,layer]; exact .under (openedAt a.productive) ih

end Direct

end StockSponsor.Live.WOEditor
