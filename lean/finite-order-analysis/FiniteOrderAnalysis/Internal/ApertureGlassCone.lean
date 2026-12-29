import FiniteOrderAnalysis.Internal.ApertureGlassRecognition

/-! Cones for the complete inspected word, including its header. -/
namespace Aperture.Names.Mixed.Numerics.Glass
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat} {B : Base}
open scoped Classical

variable {F : Nat} {w a b i v : Q B}

def room (F : Nat) (w x : Q B) :=
  valid F x ∧ ∃ t, cat w t = x

def snoc (w i : Q B) := cat w (push i 0)
def edge (F : Nat) (w i v : Q B) :=
  v=snoc w i ∧ ∃ x, room F v x

theorem snoc_cat (w i t : Q B) : cat (snoc w i) t=cat w (push i t) := by
  rw [snoc,cat_assoc,cat_push,cat_zero]

theorem rootRoom : room F 0 a ↔ valid F a :=
  ⟨And.left,fun h => ⟨h,a,cat_zero _⟩⟩

theorem smaller (e : edge F w i v) (h : room F v a) : room F w a := by
  obtain ⟨l,t,rfl⟩ := h
  rw [e.1,snoc_cat] at l ⊢
  exact ⟨l,_,rfl⟩

theorem suffix (ha : room F w a) (hb : room F w b) (l : less F b a) :
    ∃ j t, cat w (push j t) = b := by
  have e := (less_valid hb.1 ha.1).mp l
  obtain ⟨_,u,rfl⟩ := ha
  obtain ⟨_,v,rfl⟩ := hb
  rw [lex_cat] at e
  rcases word v with rfl|⟨j,t,rfl⟩
  · exact (lex_zero _ e).elim
  · exact ⟨j,t,rfl⟩

theorem childAt (hb : room F w b) {j t : Q B} (e : cat w (push j t) = b) :
    edge F w j (snoc w j) ∧ room F (snoc w j) b := by
  have hv : room F (snoc w j) b := ⟨hb.1,t,(snoc_cat _ _ _).trans e⟩
  exact ⟨⟨rfl,b,hv⟩,hv⟩

theorem splitRoom (ha : room F w a) (hb : room F w b) (l : less F b a) :
    ∃ j u, edge F w j u ∧ room F u b := by
  obtain ⟨j,t,e⟩ := suffix ha hb l
  exact ⟨j,_,childAt hb e⟩

theorem compareRoom (e : edge F w i v) (ha : room F v a)
    (hb : room F w b) (l : less F b a) :
    room F v b ∨ ∃ j u, j<i ∧ edge F w j u ∧ room F u b := by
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

theorem seenRoom (F : Nat) (p : Rich c) (u : Term c f) (v : Term c g) :
    Form B.table c (fun y => room F (f y) (g y)) :=
  (seenValid F p v).conj (someQ (F := fun y t => cat (f y) t=g y)
    (same (Term.cat (p.next _) u.old (Term.here B _)) v.old))

theorem seenEdge (F : Nat) (p : Rich c) (u : Term c f) (v : Term c g)
    (t : Term c h) : Form B.table c (fun y => edge F (f y) (g y) (h y)) :=
  (same t (Term.cat p u (v.push (Term.fixed p 0)))).conj
    (someQ (F := fun y x => room F (h y) x)
      (seenRoom F (p.next _) t.old (Term.here B _)))
variable {M : Henkin (vmax+3)} {F : Nat}

def cones (M : Henkin (vmax+3)) (F : Nat) : Basal.Cones where
  root := .zero
  inside w x := room F (BasalColours.val M w) (BasalColours.val M x)
  child w i v := edge F (BasalColours.val M w) (BasalColours.val M i) (BasalColours.val M v)

theorem laws (M : Henkin (vmax+3)) (F : Nat) :
    Basal.OrderLaws M (cones M F) (Basal.Earlier M (Graded.Wide.program F)) where
  edge := Basal.earlierVisible _ _
  inside := by
    intro Y a w x p h t
    exact seenRoom F p (Term.atom (B := BasalColours.model M) h) (Term.atom t)
  child := by
    intro Y a w i v p h t r
    exact seenEdge F p (Term.atom (B := BasalColours.model M) h) (Term.atom t) (Term.atom r)
  ordinary := by
    intro a b ha hb r
    exact BasalColours.val_lt.mpr ((less_invalid (mt rootRoom.mpr hb) (mt rootRoom.mpr ha)).mp
      ((earlier_iff F b a).mp r))
  invalid := by
    intro a b ha r
    exact mt rootRoom.mp (invalid_down (mt rootRoom.mpr ha) ((earlier_iff F b a).mp r))
  smaller := fun _ _ _ _ e h => smaller e h
  split := by
    intro w a b u v l
    obtain ⟨j,t,p,q⟩ := splitRoom (F := F) (w := BasalColours.val M w) u v
      ((earlier_iff F b a).mp l)
    refine ⟨raw j,raw t,?_⟩
    change edge _ _ (BasalColours.val M (raw j)) (BasalColours.val M (raw t)) ∧
      room _ (BasalColours.val M (raw t)) _
    rw [BasalColours.val_raw,BasalColours.val_raw]; exact ⟨p,q⟩
  compare := by
    intro w i v a b e u h l
    rcases compareRoom (F := F) (w := BasalColours.val M w) (i := BasalColours.val M i)
      (v := BasalColours.val M v) e u h ((earlier_iff F b a).mp l) with ok|⟨j,t,s,p,q⟩
    · exact Or.inl ok
    refine Or.inr ⟨raw j,raw t,?_⟩
    change Basal.Lt M (raw j) i ∧ edge _ _ (BasalColours.val M (raw j)) (BasalColours.val M (raw t)) ∧
      room _ (BasalColours.val M (raw t)) _
    rw [BasalColours.val_lt,BasalColours.val_raw,BasalColours.val_raw]; exact ⟨s,p,q⟩

end
end Aperture.Names.Mixed.Numerics.Glass
