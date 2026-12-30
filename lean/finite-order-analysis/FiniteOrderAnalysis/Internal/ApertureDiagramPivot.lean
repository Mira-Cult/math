import FiniteOrderAnalysis.Internal.ApertureDiagramStores

/-! The Z₃ roles in particular: a real and a family on reals.
Pushing a new pivot preserves the old family, not its answer at
the old newest real. -/
namespace Aperture.Names.Mixed
open Z3Source Z3Source.Diagram
variable {k : Nat} {M : Henkin k} {R F A B S T X : Nat}
  {Y : Type} {a : Y → Assign.Map}

def At (M : Henkin k) (F : Nat) (i : NumTm) (X : Nat) (z : NumTm) :=
  ∃ B, Row M .real F i B ∧ Fiber M .real B X z

def Role (M : Henkin k) (R F : Nat) (i z : NumTm) :=
  ∃ X, Row M .nat R .zero X ∧ At M F i X z

theorem Form.atFamily (M : Henkin k) (g : 3 ≤ k)
    {F X : Y → Nat} {i z : Y → NumTm} (u : Atom a .cls F) (h : Atom a .nat i)
    (w : Atom a .real X) (p : Atom a .nat z) :
    Form M a (fun y => At M (F y) (i y) (X y) (z y)) := by
  refine Form.some (s := .cls) (F := fun B y =>
    Row M .real (F y) (i y) B ∧ Fiber M .real B (X y) (z y)) g ?_
  exact Form.conj (Form.row M (s := .real) g u.old h.old (.fresh _ _))
    (Form.fiber M (s := .real) g (.fresh _ _) w.old p.old)

theorem Form.role (M : Henkin k) (g : 3 ≤ k)
    {R F : Y → Nat} {i z : Y → NumTm} (e : Atom a .real R) (u : Atom a .cls F)
    (h : Atom a .nat i) (p : Atom a .nat z) :
    Form M a (fun y => Role M (R y) (F y) (i y) (z y)) := by
  refine Form.some (s := .real) (F := fun X y =>
    Row M .nat (R y) .zero X ∧ At M (F y) (i y) X (z y)) (show 2 ≤ k by omega) ?_
  exact Form.conj (Form.row M (s := .nat) (by change 2 ≤ k; omega) e.old (.zero _) (.fresh _ _))
    (Form.atFamily M g u.old h.old (.fresh _ _) p.old)

theorem Row.atFamily {i : NumTm} (g : 3 ≤ k) (h : Row M .real F i B) (X : Nat) (z : NumTm) :
    At M F i X z ↔ Fiber M .real B X z := by
  refine ⟨?_,fun t => ⟨B,h,t⟩⟩
  rintro ⟨C,l,t⟩
  exact Test.subst (s := .cls) (P := fun c => Fiber M .real c X z) g
    (Form.fiber M (s := .real) g (.fresh _ _)
      (.old (.fixed .real X)) (.old (.fixed .nat z))) (Row.unique g l h) t

theorem Row.roleAt (g : 3 ≤ k) (h : Row M .nat R .zero A) (F : Nat) (i z : NumTm) :
    Role M R F i z ↔ At M F i A z := by
  have l : 2 ≤ k := by omega
  refine ⟨?_,fun t => ⟨A,h,t⟩⟩
  rintro ⟨X,b,t⟩
  exact Test.subst (s := .real) (P := fun x => At M F i x z) l
    (Form.atFamily M g (.old (.fixed .cls F)) (.old (.fixed .nat i)) (.fresh _ _)
      (.old (.fixed .nat z))) (Row.unique l b h) t

theorem freshPivot (g : 3 ≤ k)
    (u : Push M .nat R A S) (v : Push M .real F B T) (i z : NumTm) :
    Role M S T i.succ z ↔ At M F i A z := by
  rw [Row.roleAt g u.1]
  exact exists_congr fun C => and_congr (v.2 i C) Iff.rfl

theorem install (M : Henkin k) (g : 3 ≤ k) {P : NumTm → Prop} {Q : Nat → NumTm → Prop}
    (h : Test M .nat P) (v : Uniform M .real Q) (R F : Nat) :
    ∃ A B S T, Push M .nat R A S ∧ Push M .real F B T ∧
      (∀ z, Fiber M .nat S z .zero ↔ P z) ∧
      (∀ X z, At M T .zero X z ↔ Q X z) ∧
      (∀ z, Role M S T .zero z ↔ Q A z) ∧
      (∀ i z, Role M S T i.succ z ↔ At M F i A z) := by
  have l : 2 ≤ k := by omega
  obtain ⟨A,a⟩ := Test.comprehension l h
  obtain ⟨B,b,_⟩ := Uniform.graph v l g
  obtain ⟨S,s⟩ := push M l (s := .nat) l R A
  obtain ⟨T,t⟩ := push M l (s := .real) g F B
  exact ⟨A,B,S,T,s,t,fun z => (s.1 z).trans (a z),
    fun X z => (t.1.atFamily g X z).trans (b X z),
    fun z => (s.1.roleAt g T .zero z).trans ((t.1.atFamily g A z).trans (b A z)),
    freshPivot g s t⟩

theorem noStale (M : Henkin k) (g : 3 ≤ k) :
    ∃ R F A B S T, Push M .nat R A S ∧ Push M .real F B T ∧
      ¬Role M R F .zero .zero ∧ Role M S T (.succ .zero) .zero := by
  have l : 2 ≤ k := by omega
  have all : Test M .nat (fun _ => True) :=
    (Form.eq M (s := .nat) (by change 0 < k; omega) (Atom.zero _) (Atom.zero _)).iffOf
      (fun _ => ⟨fun _ => trivial,fun _ => Equal.refl l .zero⟩)
  have q : Uniform M .real (fun X z => Member M .nat z X) :=
    fun _ x z => Form.mem M (s := .nat) l z x
  obtain ⟨R',r⟩ := Test.comprehension (s := .nat) (P := fun _ => ¬True) l all.neg
  obtain ⟨A,a⟩ := Test.comprehension (s := .nat) (P := fun _ => True) l all
  obtain ⟨B,b,_⟩ := Uniform.graph (s := .real) (R := fun X z => Member M .nat z X) q l g
  obtain ⟨R,u⟩ := constant M l (s := .nat) l R'
  obtain ⟨F,v⟩ := constant M l (s := .real) g B
  obtain ⟨S,s⟩ := push M l (s := .nat) l R A
  obtain ⟨T,t⟩ := push M l (s := .real) g F B
  refine ⟨R,F,A,B,S,T,s,t,?_,?_⟩
  · rw [Row.roleAt g (u _),Row.atFamily g (v _),b,r]
    exact fun h => h trivial
  · rw [freshPivot g s t,Row.atFamily g (v _),b,a]
    trivial

end Aperture.Names.Mixed

