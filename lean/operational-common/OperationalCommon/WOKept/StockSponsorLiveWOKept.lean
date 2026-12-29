import OperationalCommon.WOSingle.StockSponsorLiveWOSingle


/-!
**Search terms** · execution tree of proof edits alone, discard every zero-cost
physical step, two moves per numerical opening and one final retirement,
unique filtered tree from actual tick and charge.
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

/-- Defined independently of the program projection or the visible
tree. A dropped instruction must be silent for *every* possible input.
The final state has no outgoing transition. -/
inductive Kept (b : Graded.Raw.Body g d) : Frame g d → Tree Nat → Prop where
  | stop {s} : (∀ n, tick b s n = none) → Kept b s .leaf
  | skip {s v a} : (∀ n, tick b s n = some v) → charge s v = 0 → Kept b v a → Kept b s a
  | edit {s f} (v : Nat → Frame g d) : (∀ n, tick b s n = some (v n)) →
      (∀ n, charge s (v n) = 1) → (∀ n, Kept b (v n) (f n)) → Kept b s (.node f)

theorem Kept.unique (h : Kept b x t) (r : Kept b x u) : t = u := by
  induction h generalizing u with
  | stop z =>
    cases r with
    | stop => rfl
    | skip e _ _ | edit _ e _ _ => cases (z 0).symm.trans (e 0)
  | skip e q _ ih =>
    cases r with
    | stop z => cases (z 0).symm.trans (e 0)
    | skip e' _ a =>
      cases Option.some.inj ((e 0).symm.trans (e' 0))
      exact ih a
    | edit _ e' q' _ =>
      have w := Option.some.inj ((e 0).symm.trans (e' 0))
      rw [w,q'] at q
      contradiction
  | edit v e q _ ih =>
    cases r with
    | stop z => cases (z 0).symm.trans (e 0)
    | skip e' q' _ =>
      have w := Option.some.inj ((e' 0).symm.trans (e 0))
      rw [w,q] at q'
      contradiction
    | edit v' e' _ a =>
      congr 1
      funext n
      have w := Option.some.inj ((e n).symm.trans (e' n))
      exact ih n (w.symm ▸ a n)

theorem Kept.upper (h : Kept b x t) (r : Full b x u) : t ≼ u := by
  induction h generalizing u with
  | stop => trivial
  | skip e _ _ ih =>
    cases r with
    | halt z => cases (z 0).symm.trans (e 0)
    | @next _ f v e' a =>
      have w := Option.some.inj ((e 0).symm.trans (e' 0))
      exact Tree.trans (ih (w.symm ▸ a 0)) (Tree.child f 0)
  | edit v e _ _ ih =>
    cases r with
    | halt z => cases (z 0).symm.trans (e 0)
    | next v' e' a =>
      intro n
      have w := Option.some.inj ((e n).symm.trans (e' n))
      exact ⟨n,ih n (w.symm ▸ a n)⟩

/-- From an already exposed or closed frame. -/
def remaining : Tree Nat → Tree Nat
  | .leaf => .leaf
  | .node f => .node fun j => .node fun _ => remaining (f j)

def expanded (t : Tree Nat) : Tree Nat := .node fun _ => remaining t

theorem visibleLower (t : Tree Nat) : t ≼ expanded t := by
  induction t with
  | leaf => trivial
  | node f ih =>
    apply Tree.trans _ (Tree.child (fun _ : Nat => remaining (.node f)) 0)
    exact fun j => ⟨j,ih j⟩

theorem askCost (b : Graded.Raw.Body g d) (v : Graded.Raw.Value g d) l f c w (j : Nat) :
    entryCost (child b v l f c w j) = 0 := rfl

theorem Driven.filter (h : Driven i b x t u) :
    Kept b x (if entryCost x = 1 then remaining t else expanded t) := by
  induction h with
  | done _ =>
    change Kept _ _ (remaining .leaf)
    exact .stop fun _ => rfl
  | @ask v l f c w a z _ _ ih =>
    change Kept _ _ (remaining (.node a))
    apply Kept.edit (child b v l f c w) (fun _ => rfl) (fun _ => rfl)
    intro j
    simpa only [expanded,askCost,Nat.zero_ne_one,↓reduceIte] using ih j
  | @privateStep v l op c w a z p _ ih =>
    let s : Frame g d := ⟨.run v (op::l),c,w⟩
    let y := quiet b v l op c w
    have k : site s = none := by
      cases op <;> first | rfl | contradiction
    have q : entryCost s = 0 := by rw [entryCost,k]; rfl
    have e (j : Nat) : tick b s j = some y := by
      simp only [s,tick,p,Bool.false_eq_true,↓reduceIte,y,quiet]
    have l : charge s y = entryCost y := by rw [charge,k]; rfl
    change Kept b s _
    rw [q,ite_eq_right Nat.zero_ne_one]
    change Kept b y (if entryCost y = 1 then remaining a else expanded a) at ih
    by_cases r : entryCost y = 1
    · rw [ite_eq_left r] at ih
      exact .edit (fun _ => y) e (fun _ => l.trans r) (fun _ => ih)
    · have v := atMost y
      rw [ite_eq_right r] at ih
      exact .skip e (by omega) ih

theorem actualEdits (h : 2 ≤ k) (i : Target.Input k) :
    Kept (body i) (initial (grade i) (width i)) (expanded (Target.tree i false)) :=
  (driven h i).filter

#print axioms actualEdits

end Machine

end StockSponsor.Live.WOEditor
