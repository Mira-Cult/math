import FiniteOrderAnalysis.Internal.ApertureDiagramDecode

/-! Definable relations R(x,i) on an admitted sort and a number
have an honest graph one sort higher; each numerical section is a
real. The tests themselves need not form another set. -/
namespace Aperture.Names.Mixed
open Bridge Z3Source Z3Source.Diagram
variable {k : Nat} {M : Henkin k} {s : SortTy} {x y t u : Ob s} {i j G : Nat}
  {Y : Type} {a : Y → Assign.Map}

def Rich (a : Y → Assign.Map) :=
  ∀ (s : SortTy) (u : Ob s), Atom a s (fun _ => u)

theorem root : Rich base := Atom.fixed

theorem Rich.next (h : Rich a) (s : SortTy) : Rich (ext s a) :=
  fun t u => (h t u).old

def Uniform (M : Henkin k) (s : SortTy) (R : Ob s → NumTm → Prop) :=
  ∀ {Y : Type} {a : Y → Assign.Map} {x : Y → Ob s} {n : Y → NumTm},
    Rich a → Atom a s x → Atom a .nat n → Form M a (fun y => R (x y) (n y))

def Fiber (M : Henkin k) (s : SortTy) (G : Nat) (x : Ob s) (n : NumTm) :=
  ∃ t, Tag M s x n t ∧ Member M s t G

theorem Uniform.fiber (M : Henkin k) (r : s.level+1 < k) (G : Nat) :
    Uniform M s (Fiber M s G) := by
  intro Y a x n h l w
  have b := Nat.lt_of_succ_lt r
  apply Form.some (s := s) (F := fun t y => Tag M s (x y) (n y) t ∧ Member M s t G) b
  exact Form.conj (Form.tag M b l.old w.old (.fresh s _))
    (Form.mem M r (.fresh s _) ((h (.set s) G).old))

variable {R : Ob s → NumTm → Prop} {n m : NumTm}

theorem Uniform.rewrite (d : Uniform M s R) (g : 2 ≤ k) (r : s.level < k)
    (e : Same M s x y) (h : Equal M n m) (p : R x n) : R y m := by
  have v := Test.subst (s := s) (P := fun z => R z n) r
    (d (root.next _) (.fresh _ _) (.old (.fixed .nat n))) e p
  exact Test.subst (s := .nat) (P := fun z => R y z)
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) g)
    (d (root.next _) (.old (.fixed s y)) (.fresh _ _)) h v

theorem Uniform.image (d : Uniform M s R) (g : 2 ≤ k) (r : s.level < k) :
    Test M s (fun t => ∃ x n, Tag M s x n t ∧ R x n) := by
  have u : SortTy.nat.level < k := Nat.lt_of_lt_of_le (by decide : 0 < 2) g
  refine Form.some (a := ext s base) r (F := fun x y => ∃ n, Tag M s x n y.1 ∧ R x n) ?_
  refine Form.some (a := ext s (ext s base)) u (F := fun n y => Tag M s y.1 n y.2.1 ∧ R y.1 n) ?_
  exact Form.conj (Form.tag M r (.old (.fresh s _)) (.fresh _ _) (.old (.old (.fresh s _))))
    (d (((root.next _).next _).next _) (.old (.fresh s _)) (.fresh _ _))

theorem Uniform.graph (d : Uniform M s R) (g : 2 ≤ k) (r : s.level+1 < k) :
    ∃ G : Nat, (∀ x n, Fiber M s G x n ↔ R x n) ∧
      ∀ t, Member M s t G → ∃ x n, Tag M s x n t := by
  have l := Nat.lt_of_succ_lt r
  obtain ⟨G,u⟩ := (d.image g l).comprehension r
  refine ⟨G,?_,?_⟩
  · intro x n
    constructor
    · rintro ⟨t,b,h⟩
      obtain ⟨y,m,a,p⟩ := (u t).mp h
      obtain ⟨v,w⟩ := Tag.inj g l a b
      exact d.rewrite g l v w p
    · intro h
      obtain ⟨t,b⟩ := tagExists M g l x n
      exact ⟨t,b,(u t).mpr ⟨x,n,b,h⟩⟩
  · intro t h
    obtain ⟨x,n,a,_⟩ := (u t).mp h
    exact ⟨x,n,a⟩

theorem Uniform.section (d : Uniform M s R) (g : 2 ≤ k) (x : Ob s) :
    ∃ A, ∀ n, Member M .nat n A ↔ R x n :=
  Test.comprehension (s := .nat) (P := fun z => R x z) (M := M) g
    (d (root.next _) (.old (.fixed s x)) (.fresh _ _))

theorem Uniform.column (d : Uniform M s R) (r : s.level+1 < k) (n : NumTm) :
    ∃ A, ∀ x, Member M s x A ↔ R x n :=
  Test.comprehension (s := s) (P := fun z => R z n) (M := M) r
    (d (root.next _) (.fresh s _) (.old (.fixed .nat n)))

end Aperture.Names.Mixed

