import OperationalCommon.WODisplay.StockSponsorLiveWODisplay


/-!
**Search terms** · all-oracle terminal theorem, the actual adjacent pair,
first failure index and checked last proof in the selected zipper.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Tier.Source
open Aperture.Graded
open Aperture.Graded.Realize (Shows)
open Aperture.KB (Word)
open StockSponsor.Graph (follow Legal)
open StockSponsor.Graph.Numeric (yes)
open Aperture.Graded.Wide (literal literalOrder)

namespace Machine

variable {k g d K : Nat} {i : Target.Input k} {b : Graded.Raw.Body g d}

variable {x y : Frame g d} {o : Descent.Stream} {t u : Tree Nat}

theorem Full.stops (q : Full b x u) {m} (a : walk b o m = some x) :
    ∃ n z, walk b o n = some z ∧ frame b z o = none := by
  induction q generalizing m with
  | halt e => exact ⟨_,_,a,e _⟩
  | @next v _ z e _ ih =>
    apply ih (o v.cursor.index) (m := m+1)
    rw [walk,a]
    exact e _

theorem Placed.closes (h : Placed i b K o x) (e : frame b x o = none) :
    ∃ n, answer x = some (n,o n,o (n+1)) ∧ Failure.Bad (test i.code) o n ∧
      Closing i n (o n) (o (n+1)) ∧
      record o x = Graded.prefixOf (n+2) o ∧
      Mixed.selected (display i o x) (record o x) = some (.witness n (o n) (o (n+1))) := by
  obtain ⟨_,_,a⟩ := h.tree
  cases a with
  | @done v w n u z r =>
    have seen : Seen i.code o (.edge n u z) := h.seen
    obtain ⟨rfl,rfl,d⟩ := seen
    exact ⟨n,rfl,⟨d,r.bad⟩,r,rfl,Mixed.here⟩
  | privateStep p => simp only [frame,tick,p,Bool.false_eq_true,↓reduceIte] at e; contradiction
  | ask => contradiction

abbrev StateOf (i : Target.Input k) := Frame (grade i) (width i)

def run (i : Target.Input k) := walk (body i)
def price (i : Target.Input k) (x : StateOf i) := mark (k-2) x

theorem allFrames (h : 2 ≤ k) {n} {x y : StateOf i} (a : run i o n = some x)
    (e : run i o (n+1) = some y) :
    Legal (price i x) ∧ Legal (price i y) ∧ test literal (price i y) (price i x) = 1 ∧
    openings x + arrival y ≤ 3 ∧
    Path i (display i o x) (display i o y) (openings x + arrival y) := by
  unfold run at a e
  rw [walk,a] at e
  exact paid (gradeOK i) (walked h a) e

theorem delivered (h : 2 ≤ k) (i : Target.Input k) (o : Descent.Stream) :
    ∃ m x n, run i o m = some x ∧ run i o (m+1) = none ∧
      Legal (price i x) ∧ Good i (display i o x) ∧
      answer x = some (n,o n,o (n+1)) ∧ Failure.Bad (test i.code) o n ∧
      Closing i n (o n) (o (n+1)) ∧
      record o x = Graded.prefixOf (n+2) o ∧
      Mixed.selected (display i o x) (record o x) = some (.witness n (o n) (o (n+1))) := by
  obtain ⟨m,x,a,b⟩ := (driven h i).full.stops (o := o) (m := 0) rfl
  have q := walked h a
  obtain ⟨n,d⟩ := q.closes b
  refine ⟨m,x,n,a,?_,Graph.live q.hit,(arrivalPath q).checked.2,d⟩
  · unfold run
    rw [walk,a]
    exact b

end Machine

end StockSponsor.Live.WOEditor
