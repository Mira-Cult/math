import FiniteOrderAnalysis.Internal.ApertureHeightLeast

/-! A local KB argument. For a named set of codes with no least
element, some child cone has the same defect. We do not construct
a path through the tree or assume a general KB reversal principle. -/
namespace Aperture.Names.Mixed.Height
open Z3Source Z3Source.Diagram
variable {vmax : Nat}

structure Cones where
  root : N
  inside : N → N → Prop -- prefix, code
  child : N → N → N → Prop -- prefix, next digit, extended prefix

variable {M : Henkin (vmax+3)} {T : Cones} {P : N → Prop} {R : N → N → Prop}
  {w a b : N}

structure OrderLaws (M : Henkin (vmax+3)) (T : Cones) (R : N → N → Prop) : Prop where
  edge : Binary M R
  inside : Binary M T.inside
  child : Triple M T.child
  ordinary : ∀ a b, ¬T.inside T.root a → ¬T.inside T.root b → R b a → Lt M b a
  invalid : ∀ a b, ¬T.inside T.root a → R b a → ¬T.inside T.root b
  smaller : ∀ w i v x, T.child w i v → T.inside v x → T.inside w x
  split : ∀ w a b, T.inside w a → T.inside w b → R b a →
    ∃ i v, T.child w i v ∧ T.inside v b
  compare : ∀ w i v a b, T.child w i v → T.inside v a → T.inside w b → R b a →
    T.inside v b ∨ ∃ j u, Lt M j i ∧ T.child w j u ∧ T.inside u b

def Descent (R : N → N → Prop) (P : N → Prop) :=
  (∃ x, P x) ∧ ∀ x, P x → ∃ y, P y ∧ R y x

def Defect (T : Cones) (R : N → N → Prop) (P : N → Prop) (w : N) :=
  Descent R (fun x => T.inside w x ∧ P x)

def Occupied (T : Cones) (P : N → Prop) (w i : N) :=
  ∃ v, T.child w i v ∧ ∃ x, T.inside v x ∧ P x

theorem occupiedVisible (t : OrderLaws M T R) (p : Unary M P) (w : N) :
    Unary M (Occupied T P w) := by
  intro Y a i r z
  refine Form.some (s := .nat) (F := fun v y =>
    T.child w (i y) v ∧ ∃ x, T.inside v x ∧ P x) numerals ?_
  have h := r.next .nat
  refine Form.conj (t.child h (h .nat w) z.old (.fresh _ _)) ?_
  exact Form.some (s := .nat) (a := ext .nat a)
    (F := fun x q => T.inside q.1 x ∧ P x) numerals
    (.conj (t.inside (h.next _) (.old (.fresh _ _)) (.fresh _ _))
      (p (h.next _) (.fresh _ _)))

theorem defectVisible (t : OrderLaws M T R) (p : Unary M P) : Unary M (Defect T R P) := by
  intro Y a w r z
  have h := r.next .nat
  have f : Form M (ext .nat a) (fun q => T.inside (w q.2) q.1 ∧ P q.1) :=
    Form.conj (t.inside h z.old (.fresh _ _)) (p h (.fresh _ _))
  refine Form.conj (Form.some (s := .nat)
    (F := fun x y => T.inside (w y) x ∧ P x) numerals f) ?_
  refine Form.every (s := .nat) (F := fun x y => T.inside (w y) x ∧ P x →
    ∃ u, (T.inside (w y) u ∧ P u) ∧ R u x) numerals (.arr f ?_)
  have e := h.next .nat
  exact Form.some (s := .nat) (a := ext .nat a)
    (F := fun u q => (T.inside (w q.2) u ∧ P u) ∧ R u q.1) numerals
    (.conj (.conj (t.inside e z.old.old (.fresh _ _)) (p e (.fresh _ _)))
      (t.edge e (.fresh _ _) (.old (.fresh _ _))))

theorem rootDefect (t : OrderLaws M T R) (p : Unary M P) (d : Descent R P) :
    Defect T R P T.root := by
  have valid (x : N) (u : P x) : T.inside T.root x := by
    apply Classical.byContradiction
    intro h
    have r : Unary M (fun y => P y ∧ ¬T.inside T.root y) :=
      fun e l => Form.conj (p e l) (t.inside e (e .nat _) l).neg
    obtain ⟨a,⟨f,g⟩,m⟩ := least (P := fun y => P y ∧ ¬T.inside T.root y) r ⟨x,u,h⟩
    obtain ⟨b,z,q⟩ := d.2 a f
    have v := t.invalid a b g q
    exact m b (t.ordinary a b g v q) ⟨z,v⟩
  obtain ⟨x,e⟩ := d.1
  refine ⟨⟨x,valid _ e,e⟩,?_⟩
  rintro a ⟨_,q⟩
  obtain ⟨y,h,t⟩ := d.2 a q
  exact ⟨y,⟨valid _ h,h⟩,t⟩

theorem lowerDefect (t : OrderLaws M T R) (p : Unary M P) (d : Defect T R P w) :
    ∃ i v, T.child w i v ∧ Defect T R P v := by
  have occ : ∃ i, Occupied T P w i := by
    obtain ⟨x,h⟩ := d.1
    obtain ⟨y,u,r⟩ := d.2 x h
    obtain ⟨i,v,l,e⟩ := t.split w x y h.1 u.1 r
    exact ⟨i,v,l,y,e,u.2⟩
  obtain ⟨i,⟨v,h,q⟩,min⟩ := least (occupiedVisible t p w) occ
  refine ⟨i,v,h,q,?_⟩
  rintro x ⟨f,g⟩
  obtain ⟨y,u,r⟩ := d.2 x ⟨t.smaller _ _ _ _ h f,g⟩
  rcases t.compare _ _ _ _ _ h f u.1 r with e|⟨j,z,l,b,a⟩
  · exact ⟨y,⟨e,u.2⟩,r⟩
  · exact (min j l ⟨z,b,y,a,u.2⟩).elim

theorem coneStep (t : OrderLaws M T R) (p : Unary M P)
    (u : ∀ i v, T.child w i v → ¬Defect T R P v) : ¬Defect T R P w := by
  intro d
  obtain ⟨i,v,h,e⟩ := lowerDefect t p d
  exact u i v h e

end Aperture.Names.Mixed.Height
