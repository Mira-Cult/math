import OperationalCommon.WOAccounting.StockSponsorLiveWOAccounting


/-!
**Search terms** · proof-shape anti-padding test, old cut after structural
transport, erase every formula, name, stored source, grade, label and
state. Only open versus other and the omega-rule branching remain.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Tier.Source

/-- Preserve only the old cut at the head beneath weakenings/exchanges.
Any other head, including an answer or exposed contraction, is clear. -/
inductive Shape where
  | pivot
  | clear
  | split (f : Nat → Shape)

namespace Shape
variable {k : Nat} {i : Target.Input k}

def stock : Pf → Shape
  | .wkL _ q | .unfocusL _ q => stock q
  | .cut _ _ _ => .pivot
  | _ => .clear

def erase : Mixed → Shape
  | .stock q => stock q
  | .witness _ _ _ => .clear
  | .spine c q =>
    match q.finite with
    | some u => stock (c.request u)
    | none => erase q
  | .omegaL _ f => .split fun j => erase (f j)

theorem pending (i : Target.Input k) (c : Cursor) : erase (Mixed.pending i c) = .pivot := by
  cases c <;> rfl

theorem waiting (i : Target.Input k) (c : Cursor) :
    erase (Mixed.waiting i c) = stock (c.expose i) ∧ stock (c.expose i) = .clear := by
  cases c <;> exact ⟨rfl,rfl⟩

theorem witness (p : PR 2) (n x y : Nat) (q : Pf) :
    erase (.witness n x y) = stock (close p n x y q) := rfl

def path : List Nat → Shape
  | [] => .clear
  | j::r => .split fun n => if j = n then path r else .pivot

theorem nonempty (r : List Nat) : path r ≠ .pivot := by cases r <;> intro h <;> cases h

theorem inj {r v : List Nat} (e : path r = path v) : r = v := by
  induction r generalizing v with
  | nil => cases v with
    | nil => rfl
    | cons => cases e
  | cons j r ih =>
    cases v with
    | nil => cases e
    | cons n v =>
      rw [path,path] at e
      have a := congrFun (Shape.split.inj e) j
      simp only [↓reduceIte] at a
      split at a
      · subst n
        rw [ih a]
      · exact False.elim (nonempty r a)

theorem plug (i : Target.Input k) (c : Cursor) (r : List Nat) (s : Mixed)
    (h : erase s = .clear) :
    erase (Mixed.plug i c r s) = path r := by
  induction r generalizing c with
  | nil => exact h
  | cons j r ih =>
    change Shape.split (fun n => erase (Mixed.choose i c j (Mixed.plug i (c.read j) r s) n)) =
      path (j::r)
    rw [path]
    congr 1
    funext n
    unfold Mixed.choose
    split
    · exact ih _
    · exact pending _ _

end Shape

end StockSponsor.Live.WOEditor
