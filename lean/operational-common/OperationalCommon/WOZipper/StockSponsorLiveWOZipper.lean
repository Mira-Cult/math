import OperationalCommon.WOSplice.StockSponsorLiveWOSplice


/-!
**Search terms** · focused WO proof zipper, keep all unchosen premises, plugged
whole-root edits, verification of the chosen child after arbitrarily
many demand openings.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Tier.Source
variable {k : Nat} {i : Target.Input k} {c : Cursor} {r : List Nat} {s t : Mixed}

namespace Mixed

def choose (i : Target.Input k) (c : Cursor) (j : Nat) (t : Mixed) (n : Nat) :=
  if j = n then t else pending i (c.read n)

def layer (i : Target.Input k) (c : Cursor) (j : Nat) (t : Mixed) :=
  spine c (omegaL c (choose i c j t))

def plug (i : Target.Input k) (c : Cursor) : List Nat → Mixed → Mixed
  | [], t => t
  | j::r, t => layer i c j (plug i (c.read j) r t)

def focus : Cursor → List Nat → Cursor
  | c, [] => c
  | c, j::r => focus (c.read j) r

def selected : Mixed → List Nat → Option Mixed
  | t, [] => some t
  | .spine _ (.omegaL _ f), j::r => selected (f j) r
  | _, _::_ => none

theorem here : selected (plug i c r t) r = some t := by
  induction r generalizing c with
  | nil => rw [selected,plug]
  | cons j r ih => simp only [plug,layer,selected,choose,↓reduceIte,ih]

theorem focusAppend (c : Cursor) (r v : List Nat) :
    focus c (r ++ v) = focus (focus c r) v := by
  induction r generalizing c with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem plugAppend (i : Target.Input k) (c : Cursor) (r v : List Nat) (t : Mixed) :
    plug i c (r ++ v) t = plug i c r (plug i (focus c r) v t) := by
  induction r generalizing c with
  | nil => rfl
  | cons j r ih => simp only [List.cons_append,plug,ih,focus]

theorem allSaved (i : Target.Input k) (c : Cursor) (j : Nat) :
    layer i c j (pending i (c.read j)) = renew i c := by
  unfold layer renew family
  congr 2
  funext n
  unfold choose
  split
  · subst n; rfl
  · rfl

inductive Trail (i : Target.Input k) : Cursor → List Nat → Prop where
  | nil (a) : Trail i a []
  | cons {a j v} : Cursor.Issue i a → Trail i (a.read j) v → Trail i a (j::v)

theorem Trail.snoc (h : Trail i c r) (e : Cursor.Issue i (focus c r)) (j : Nat) :
    Trail i c (r ++ [j]) := by
  induction h with
  | nil => exact .cons e (.nil _)
  | cons a _ ih => exact .cons a (ih e)

theorem keep (a : Cursor.Issue i c) (j : Nat)
    (h : Typed i t ((c.read j).goal i.code)) : Typed i (layer i c j t) (c.goal i.code) := by
  apply Typed.spine a
  apply Typed.omegaL a
  intro n
  unfold choose
  split
  · subst n; exact h
  · apply Typed.stock
    rw [Cursor.reply]
    simpa only [Cursor.side,Cursor.instantiateAt] using (a.resume n).1

theorem plugged (h : Trail i c r) (v : Typed i t ((focus c r).goal i.code)) :
    Typed i (plug i c r t) (c.goal i.code) := by
  induction h with
  | nil => exact v
  | cons a _ ih => exact keep a _ (ih v)

/-- Selected local edits closed only under the actual saved contexts.
Renewal factors through waiting and the same-sequent splice in splice.
A terminal certificate may be displayed on the arrival instruction. -/
inductive Edit (i : Target.Input k) : Mixed → Mixed → Prop where
  | expose {a} : Cursor.Issue i a → Edit i (pending i a) (waiting i a)
  | replace {a} : Cursor.Issue i a → Edit i (waiting i a) (renew i a)
  | finish {n x y} : Closing i n x y →
      Edit i (pending i (.edge n x y)) (.witness n x y)
  | under {a j p q} : Cursor.Issue i a → Edit i p q →
      Edit i (layer i a j p) (layer i a j q)

theorem inside (h : Trail i c r) (e : Edit i s t) :
    Edit i (plug i c r s) (plug i c r t) := by
  induction h with
  | nil => exact e
  | cons a _ ih => exact .under a ih

def openAt (i : Target.Input k) (c : Cursor) (r : List Nat) :=
  plug i c r (pending i (focus c r))

theorem dispatch (h : Trail i c r) (a : Cursor.Issue i (focus c r)) (j : Nat) :
    let mid := plug i c r (waiting i (focus c r))
    let after := openAt i c (r ++ [j])
    Edit i (openAt i c r) mid ∧ Typed i mid (c.goal i.code) ∧ Edit i mid after ∧
    Typed i after (c.goal i.code) ∧
    selected after (r ++ [j]) = some (pending i ((focus c r).read j)) := by
  intro mid after
  have q : after = plug i c r (renew i (focus c r)) := by
    unfold after openAt
    rw [plugAppend,focusAppend,plug,plug,focus,focus,allSaved]
  have u := (splice a).2.2.2.2
  refine ⟨inside h (.expose a),plugged h u.1,q.symm ▸ inside h (.replace a),
    q.symm ▸ plugged h u.2,?_⟩
  unfold after openAt
  rw [here,focusAppend]
  rfl

theorem retire (h : Trail i c r) {n x y : Nat} (eq : focus c r = .edge n x y)
    (a : Closing i n x y) :
    let after := plug i c r (.witness n x y)
    Edit i (openAt i c r) after ∧ Typed i after (c.goal i.code) ∧
    selected after r = some (.witness n x y) := by
  intro after
  unfold openAt
  rw [eq]
  exact ⟨inside h (.finish a),plugged h (eq.symm ▸ Typed.witness a),here⟩

end Mixed

end StockSponsor.Live.WOEditor
