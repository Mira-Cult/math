import OperationalCommon.WODriven.StockSponsorLiveWODriven


/-!
**Search terms** · actual reply prefix, unique witness position, paid terminal,
whole-proof snapshot, ordered occurrence under all previous openings.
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

def record (o : Descent.Stream) (x : Frame g d) := Graded.prefixOf x.cursor.index o

theorem snoc (n : Nat) (o : Descent.Stream) :
    Graded.prefixOf (n+1) o = Graded.prefixOf n o ++ [o n] := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    rw [Graded.prefixOf,ih,Graded.prefixOf,List.cons_append]
    rfl

def Seen (p : PR 2) (o : Descent.Stream) : Cursor → Prop
  | .start => True
  | .first a => a = o 0
  | .edge n a z => a = o n ∧ z = o (n+1) ∧ ∀ j, j < n → test p (o (j+1)) (o j) = 1

theorem Seen.next {p : PR 2} {c : Cursor} (a : Seen p o c) (h : c.More p) :
    Seen p o (c.read (o c.index)) := by
  cases c with
  | start => rfl
  | first x => exact ⟨a,rfl,fun _ lt => False.elim (by omega)⟩
  | edge n x y =>
    obtain ⟨rfl,rfl,d⟩ := a
    refine ⟨rfl,rfl,?_⟩
    intro j b
    rcases Nat.lt_succ_iff_lt_or_eq.mp b with l|rfl
    · exact d j l
    · exact h

/-- A proof zipper at a reached physical configuration. All fields are
invariants of the deterministic transition function. -/
structure Placed (i : Target.Input k) (b : Graded.Raw.Body g d) (K : Nat)
    (o : Descent.Stream) (x : Frame g d) : Prop where
  hit : Hit K x
  tree : ∃ t u, Driven i b x t u
  trail : Mixed.Trail i .start (record o x)
  cursor : Mixed.focus .start (record o x) = x.cursor
  seen : Seen i.code o x.cursor

theorem start (h : 2 ≤ k) (i : Target.Input k) (o : Descent.Stream) :
    Placed i (body i) (k-2) o (initial (grade i) (width i)) :=
  ⟨rfl,⟨_,_,driven h i⟩,.nil _,rfl,trivial⟩

inductive Shift (i : Target.Input k) (o : Descent.Stream) (x y : Frame g d) : Prop where
  | silent : ¬ Waiting x → y.cursor = x.cursor → Shift i o x y
  | read : Waiting x → Cursor.Issue i x.cursor →
      y.cursor = x.cursor.read (o x.cursor.index) →
      y.word = x.word ++ [o x.cursor.index] → Shift i o x y

theorem step (le : g ≤ K) (h : Placed i b K o x) (e : frame b x o = some y) :
    Placed i b K o y ∧ Shift i o x y := by
  have hit := (Hit.step le h.hit e).1
  obtain ⟨_,_,a⟩ := h.tree
  cases a with
  | done => contradiction
  | @privateStep v l op c w _ _ p d =>
    simp only [frame,tick,p,Bool.false_eq_true,↓reduceIte,Option.some.injEq] at e
    subst y
    refine ⟨⟨hit,⟨_,_,d⟩,h.trail,h.cursor,h.seen⟩,.silent ?_ rfl⟩
    rintro ⟨_,_,_,r⟩
    cases r
    contradiction
  | @ask v l f c w _ _ a d =>
    have eq : child b v l f c w (o c.index) = y := Option.some.inj e
    subst y
    refine ⟨⟨hit,⟨_,_,d _⟩,?_,?_,Seen.next h.seen a.productive⟩,
      .read ⟨_,_,_,rfl⟩ a rfl rfl⟩
    · unfold record
      simp only [child,Cursor.position,snoc]
      exact h.trail.snoc (h.cursor.symm ▸ a) _
    · unfold record
      simp only [child,Cursor.position,snoc,Mixed.focusAppend]
      exact congrArg (fun z => Cursor.read z (o c.index)) h.cursor

def walk (b : Graded.Raw.Body g d) (o : Descent.Stream) : Nat → Option (Frame g d)
  | 0 => some (initial g d)
  | n+1 => (walk b o n).bind fun z => frame b z o

theorem walked {x : Frame (grade i) (width i)} {n}
    (h : 2 ≤ k) (e : walk (body i) o n = some x) : Placed i (body i) (k-2) o x := by
  induction n generalizing x with
  | zero =>
    cases e
    exact start h i o
  | succ n ih =>
    rw [walk,Option.bind_eq_some_iff] at e
    obtain ⟨w,u,v⟩ := e
    exact (step (gradeOK i) (ih u) v).1

end Machine

end StockSponsor.Live.WOEditor
