import FiniteOrderAnalysis.Internal.ApertureColourChecker

/-! Local cone rules from the literal coded lexicographic comparator. A child is present iff its cone has a valid extension (possibly empty). -/
namespace Aperture.Names.Mixed.Numerics.SharedColours
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat}
variable {B : Base} {m n : Nat}

open scoped Classical

variable {F : Nat} {d : Nat} {w a b i v : Q B}

def room (F : Nat) (d : Nat) (w x : Q B) :=
  valid F d x ∧ ∃ t, cat w t = x

def snoc (w i : Q B) := cat w (push i 0)
def edge (F : Nat) (d : Nat) (w i v : Q B) :=
  v=snoc w i ∧ ∃ x, room F d v x

theorem snoc_cat (w i t : Q B) : cat (snoc w i) t=cat w (push i t) := by
  rw [snoc,cat_assoc,cat_push,cat_zero]

theorem rootRoom : room F d 0 a ↔ valid F d a :=
  ⟨And.left,fun h => ⟨h,a,cat_zero _⟩⟩

theorem smaller (e : edge F d w i v) (h : room F d v a) : room F d w a := by
  obtain ⟨l,t,rfl⟩ := h
  rw [e.1,snoc_cat] at l ⊢
  exact ⟨l,_,rfl⟩

theorem suffix (ha : room F d w a) (hb : room F d w b) (l : less F d b a) :
    ∃ j t, cat w (push j t) = b := by
  have e := (less_valid hb.1 ha.1).mp l
  obtain ⟨_,u,rfl⟩ := ha
  obtain ⟨_,v,rfl⟩ := hb
  rw [lex_cat] at e
  rcases word v with rfl|⟨j,t,rfl⟩
  · exact (lex_zero _ e).elim
  · exact ⟨j,t,rfl⟩

theorem childAt (hb : room F d w b) {j t : Q B} (e : cat w (push j t) = b) :
    edge F d w j (snoc w j) ∧ room F d (snoc w j) b := by
  have hv : room F d (snoc w j) b := ⟨hb.1,t,(snoc_cat _ _ _).trans e⟩
  exact ⟨⟨rfl,b,hv⟩,hv⟩

theorem splitRoom (ha : room F d w a) (hb : room F d w b) (l : less F d b a) :
    ∃ j u, edge F d w j u ∧ room F d u b := by
  obtain ⟨j,t,e⟩ := suffix ha hb l
  exact ⟨j,_,childAt hb e⟩

theorem compareRoom (e : edge F d w i v) (ha : room F d v a)
    (hb : room F d w b) (l : less F d b a) :
    room F d v b ∨ ∃ j u, j<i ∧ edge F d w j u ∧ room F d u b := by
  obtain ⟨j,t,p⟩ := suffix (smaller e ha) hb l
  have h := childAt hb p
  by_cases z : j=i
  · rw [e.1,←z]; exact Or.inl h.2
  · refine Or.inr ⟨j,_,?_,h⟩
    have r := (less_valid hb.1 ha.1).mp l
    obtain ⟨s,m⟩ := ha.2
    rw [e.1,snoc_cat] at m
    rw [←p,←m,lex_cat,lex_push,ite_eq_right z] at r
    exact r

variable {Y : Type} {c : Y → Assign.Map} {f g h : Y → Q B}

theorem seenRoom (F : Nat) (d : Nat) (p : Rich c) (u : Term c f) (v : Term c g) :
    Form B.table c (fun y => room F d (f y) (g y)) :=
  (seenValid F d p v).conj (someQ (F := fun y t => cat (f y) t=g y)
    (same (Term.cat (p.next _) u.old (Term.here B _)) v.old))

theorem seenEdge (F : Nat) (d : Nat) (p : Rich c) (u : Term c f) (v : Term c g)
    (t : Term c h) : Form B.table c (fun y => edge F d (f y) (g y) (h y)) :=
  (same t (Term.cat p u (v.push (Term.fixed p 0)))).conj
    (someQ (F := fun y x => room F d (h y) x)
      (seenRoom F d (p.next _) t.old (Term.here B _)))

end
end Aperture.Names.Mixed.Numerics.SharedColours
