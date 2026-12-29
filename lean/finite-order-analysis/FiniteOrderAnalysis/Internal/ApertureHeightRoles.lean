import FiniteOrderAnalysis.Internal.ApertureDiagramLive

/-! In ceiling r+3, colour j+1 is a predicate attached to a carrier
    of sort j+1. It must take the actual entire newest variable of
    that sort, not the last Boolean obtained from that variable. -/
namespace Aperture.Names.Mixed.Height
open Z3Source Z3Source.Diagram
variable {k r : Nat} {M : Henkin k} {s : SortTy} {C D X B H : Nat}
  {Y : Type} {a : Y → Assign.Map}

abbrev Hue (r : Nat) := Fin (r+2)
abbrev Store (r : Nat) := Slots (r+3)
abbrev N := NumTm

def Family (M : Henkin k) (s : SortTy) (H : Nat) (i : N) (X : Nat) (z : N) :=
  ∃ B, Row M (.set s) H i B ∧ Fiber M (.set s) B X z

def Apply (M : Henkin k) (s : SortTy) (C H : Nat) (i z : N) :=
  ∃ X, Row M s C .zero X ∧ Family M s H i X z

theorem shownFamily (M : Henkin k) (g : s.level + 2 < k)
    {F X : Y → Nat} {i z : Y → N} (u : Atom a (.set (.set s)) F)
    (h : Atom a .nat i) (w : Atom a (.set s) X) (p : Atom a .nat z) :
    Form M a (fun y => Family M s (F y) (i y) (X y) (z y)) := by
  refine Form.some (s := .set (.set s)) (F := fun B y =>
    Row M (.set s) (F y) (i y) B ∧ Fiber M (.set s) B (X y) (z y)) g ?_
  exact Form.conj (Form.row M (s := .set s) g u.old h.old (.fresh _ _))
    (Form.fiber M (s := .set s) g (.fresh _ _) w.old p.old)

theorem shownApply (M : Henkin k) (g : s.level + 2 < k)
    {R F : Y → Nat} {i z : Y → N} (e : Atom a (.set s) R)
    (u : Atom a (.set (.set s)) F) (h : Atom a .nat i) (p : Atom a .nat z) :
    Form M a (fun y => Apply M s (R y) (F y) (i y) (z y)) := by
  refine Form.some (s := .set s) (F := fun X y =>
    Row M s (R y) .zero X ∧ Family M s (F y) (i y) X (z y)) (Nat.lt_of_succ_lt g) ?_
  exact Form.conj (Form.row M (s := s) (Nat.lt_of_succ_lt g) e.old (.zero _) (.fresh _ _))
    (shownFamily M g u.old h.old (.fresh _ _) p.old)

theorem familyAt {i : N} (g : s.level+2 < k) (h : Row M (.set s) H i B) (X : Nat) (z : N) :
    Family M s H i X z ↔ Fiber M (.set s) B X z := by
  refine ⟨?_,fun t => ⟨B,h,t⟩⟩
  rintro ⟨F,l,t⟩
  exact Test.subst (s := .set (.set s)) (P := fun c => Fiber M (.set s) c X z) g
    (Form.fiber M (s := .set s) g (.fresh _ _)
      (.old (.fixed (.set s) X)) (.old (.fixed .nat z))) (Row.unique g l h) t

theorem applyAt (g : s.level+2 < k) (h : Row M s C .zero X) (F : Nat) (i z : N) :
    Apply M s C F i z ↔ Family M s F i X z := by
  have l := Nat.lt_of_succ_lt g
  refine ⟨?_,fun t => ⟨X,h,t⟩⟩
  rintro ⟨A,b,t⟩
  exact Test.subst (s := .set s) (P := fun x => Family M s F i x z) l
    (shownFamily M g (.old (.fixed (.set (.set s)) F)) (.old (.fixed .nat i)) (.fresh _ _)
      (.old (.fixed .nat z))) (Row.unique l b h) t

theorem freshAt {F : Nat} (g : s.level+2 < k)
    (u : Push M s C X D) (v : Push M (.set s) F B H) (i z : N) :
    Apply M s D H i.succ z ↔ Family M s F i X z := by
  rw [applyAt g u.1]
  exact exists_congr fun E => and_congr (v.2 i E) Iff.rfl

def Selected (M : Henkin (r+3)) (G : Store r) (c : Hue r) (i u : N) : Prop :=
  Fin.cases (Fiber M .nat (G (0 : Hue r)) u i)
    (fun j => Apply M (axis j.val) (G j.castSucc) (G j.succ) i u) c

theorem showSelection (M : Henkin (r+3)) {G : Y → Store r} {i u : Y → N} (c : Hue r)
    (w : Fields a (signature (r+3)) G) (v : Atom a .nat i) (e : Atom a .nat u) :
    Form M a (fun y => Selected M (G y) c (i y) (u y)) := by
  cases c using Fin.cases with
  | zero => exact Form.fiber M (s := .nat) (by change 1 < r+3; omega) (w (0 : Hue r)) e v
  | succ j =>
    exact shownApply M (s := axis j.val) (fits (k := r+3) j.succ) (w j.castSucc) (w j.succ) v e

end Aperture.Names.Mixed.Height
