import OperationalCommon.WOPosition.StockSponsorLiveWOPosition


/-!
**Search terms** · strict marked macros on actual whole mixed proofs, all
intermediate sequents checked, at most three local edits for a raw
instruction, charged arrival instead of a free closing move.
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

def pending (i : Target.Input k) (o : Descent.Stream) (x : Frame g d) :=
  Mixed.openAt i .start (record o x)

def display (i : Target.Input k) (o : Descent.Stream) (x : Frame g d) :=
  match answer x with
  | none => pending i o x
  | some (n,a,z) => Mixed.plug i .start (record o x) (.witness n a z)

def Good (i : Target.Input k) (s : Mixed) := Mixed.Typed i s (Cursor.goal i.code .start)

inductive Path (i : Target.Input k) : Mixed → Mixed → Nat → Prop where
  | refl {s} : Good i s → Path i s s 0
  | cons {s v w n} : Good i s → Mixed.Edit i s v → Path i v w n → Path i s w (n+1)

theorem Path.checked {s v : Mixed} {n} (h : Path i s v n) : Good i s ∧ Good i v := by
  induction h with
  | refl g => exact ⟨g,g⟩
  | cons g _ _ ih => exact ⟨g,ih.2⟩

theorem Path.append {s v w : Mixed} {m n} (a : Path i s v m) (b : Path i v w n) :
    Path i s w (n+m) := by
  induction a with
  | refl => exact b
  | cons p e _ ih => exact .cons p e (ih b)

theorem Placed.ready (h : Placed i b K o x) : Good i (pending i o x) := by
  unfold Good pending Mixed.openAt
  apply Mixed.plugged h.trail
  rw [h.cursor]
  obtain ⟨_,_,a⟩ := h.tree
  have v := a.edits
  generalize x.cursor = r at v ⊢
  cases v with
  | retire v => exact .stock v.before
  | renew v _ => exact .stock v.before

def arrival (x : Frame g d) := if (answer x).isSome then 1 else 0

def openings (x : Frame g d) : Nat :=
  match x.raw with
  | .run _ (.ask _ :: _) => 2
  | _ => 0

theorem arrivalPath (h : Placed i b K o x) :
    Path i (pending i o x) (display i o x) (arrival x) := by
  obtain ⟨_,_,a⟩ := h.tree
  cases a with
  | @done v w n u z q =>
    have e := Mixed.retire h.trail (n := n) (x := u) (y := z) h.cursor q
    exact .cons h.ready e.1 (.refl e.2.1)
  | privateStep | ask => exact .refl h.ready

theorem Placed.fresh (h : Placed i b K o x) (e : frame b x o = some y) :
    display i o x = pending i o x := by
  obtain ⟨_,_,q⟩ := h.tree
  cases q with
  | done => contradiction
  | privateStep | ask => rfl

theorem openingPath (h : Placed i b K o x) (e : frame b x o = some y) (s : Shift i o x y) :
    Path i (display i o x) (pending i o y) (openings x) := by
  rw [h.fresh e]
  cases s with
  | silent a p =>
    have u : openings x = 0 := by
      unfold openings
      split
      · exact False.elim (a ⟨_,_,_,by assumption⟩)
      · rfl
    have eq : record o y = record o x := by unfold record; rw [p]
    unfold pending
    rw [eq,u]
    exact .refl h.ready
  | read a q p _ =>
    obtain ⟨v,f,l,eq⟩ := a
    have n : openings x = 2 := by unfold openings; rw [eq]
    have m : record o y = record o x ++ [o x.cursor.index] := by
      unfold record
      rw [p,Cursor.position,snoc]
    have r := Mixed.dispatch h.trail (h.cursor.symm ▸ q) (o x.cursor.index)
    unfold pending
    rw [m,n]
    exact .cons h.ready r.1 (.cons r.2.1 r.2.2.1 (.refl r.2.2.2.1))

theorem paid (le : g ≤ K) (h : Placed i b K o x) (e : frame b x o = some y) :
    Legal (mark K x) ∧ Legal (mark K y) ∧ test literal (mark K y) (mark K x) = 1 ∧
    openings x + arrival y ≤ 3 ∧
    Path i (display i o x) (display i o y) (openings x + arrival y) := by
  obtain ⟨u,v,z⟩ := decrease le h.hit e
  obtain ⟨q,s⟩ := step le h e
  refine ⟨u,v,z,?_,?_⟩
  · unfold openings arrival
    split <;> split <;> decide
  rw [Nat.add_comm]
  exact (openingPath h e s).append (arrivalPath q)

end Machine

end StockSponsor.Live.WOEditor
