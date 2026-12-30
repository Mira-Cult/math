import FiniteOrderAnalysis.Internal.ApertureDiagramFiber

/-! One named store, at the sort of the stored sets themselves, suffices
for a whole sequence of such sets indexed by model numbers. -/
namespace Aperture.Names.Mixed
open Z3Source Z3Source.Diagram
variable {k : Nat} {M : Henkin k} {s : SortTy} {i j : NumTm} {G A B : Nat}
  {Y : Type} {a : Y → Assign.Map}

theorem Form.fiber (M : Henkin k) (r : s.level+1 < k)
    {g : Y → Nat} {x : Y → Ob s} {n : Y → NumTm}
    (u : Atom a (.set s) g) (l : Atom a s x) (w : Atom a .nat n) :
    Form M a (fun y => Fiber M s (g y) (x y) (n y)) := by
  have b := Nat.lt_of_succ_lt r
  apply Form.some (s := s) (F := fun t y => Tag M s (x y) (n y) t ∧ Member M s t (g y)) b
  exact Form.conj (Form.tag M b l.old w.old (.fresh s _)) (Form.mem M r (.fresh s _) u.old)

def Row (M : Henkin k) (s : SortTy) (G : Nat) (i : NumTm) (A : Nat) :=
  ∀ x, Fiber M s G x i ↔ Member M s x A

theorem Form.row (M : Henkin k) (r : s.level+1 < k)
    {g z : Y → Nat} {n : Y → NumTm}
    (u : Atom a (.set s) g) (w : Atom a .nat n) (l : Atom a (.set s) z) :
    Form M a (fun y => Row M s (g y) (n y) (z y)) := by
  apply Form.every (s := s) (F := fun x y =>
    Fiber M s (g y) x (n y) ↔ Member M s x (z y)) (Nat.lt_of_succ_lt r)
  exact Form.iff (Form.fiber M r u.old (.fresh s _) w.old)
    (Form.mem M r (.fresh s _) l.old)

theorem read (M : Henkin k) (r : s.level+1 < k) (G : Nat) (i : NumTm) :
    ∃ A, Row M s G i A := by
  obtain ⟨A,h⟩ := Uniform.column (Uniform.fiber M r G) r i
  exact ⟨A,fun x => (h x).symm⟩

theorem Row.unique (r : s.level+1 < k) (u : Row M s G i A) (v : Row M s G i B) :
    Same M (.set s) A B := sameSets M r _ _ fun x => (u x).symm.trans (v x)

theorem Row.retarget (r : s.level+1 < k) (u : Row M s G i A)
    (v : Same M (.set s) A B) : Row M s G i B :=
  Test.subst (s := .set s) (P := Row M s G i) r
    (Form.row M r (.old (.fixed (.set s) G)) (.old (.fixed .nat i)) (.fresh _ _)) v u

theorem constant (M : Henkin k) (g : 2 ≤ k) (r : s.level+1 < k) (A : Nat) :
    ∃ G, ∀ i, Row M s G i A := by
  have h : Uniform M s (fun x _ => Member M s x A) :=
    fun w l _ => Form.mem M r l (w (.set s) A)
  obtain ⟨G,f,_⟩ := h.graph g r
  exact ⟨G,fun i x => f x i⟩

def Head (M : Henkin k) (s : SortTy) (G A : Nat) (x : Ob s) (i : NumTm) :=
  (Equal M i .zero ∧ Member M s x A) ∨ ∃ j, Equal M i j.succ ∧ Fiber M s G x j

theorem headUniform (M : Henkin k) (g : 2 ≤ k) (r : s.level+1 < k) (G A : Nat) :
    Uniform M s (Head M s G A) := by
  have l : SortTy.nat.level < k := Nat.lt_of_lt_of_le (by decide : 0 < 2) g
  intro Y a x n w e t
  refine Form.disj (Form.conj (Form.eq M l t (.zero _)) (Form.mem M r e (w (.set s) A))) ?_
  refine Form.some l (F := fun j y => Equal M (n y) j.succ ∧ Fiber M s G (x y) j) ?_
  exact Form.conj (Form.eq M l t.old (Atom.next (.fresh _ _)))
    ((Uniform.fiber M r G) (w.next _) e.old (.fresh _ _))

def Push (M : Henkin k) (s : SortTy) (G A H : Nat) :=
  Row M s H .zero A ∧ ∀ i B, Row M s H i.succ B ↔ Row M s G i B

theorem push (M : Henkin k) (g : 2 ≤ k) (r : s.level+1 < k) (G A : Nat) :
    ∃ H, Push M s G A H := by
  obtain ⟨H,f,_⟩ := Uniform.graph (headUniform M g r G A) g r
  refine ⟨H,?_,?_⟩
  · intro x
    rw [f]
    constructor
    · rintro (h|⟨i,h,_⟩)
      · exact h.2
      · exact (notZero M g i (Equal.symm g h)).elim
    · exact fun h => .inl ⟨Equal.refl g _,h⟩
  · intro i B
    have h (x) : Fiber M s H x i.succ ↔ Fiber M s G x i := by
      rw [f]
      constructor
      · rintro (l|⟨j,e,u⟩)
        · exact (notZero M g i l.1).elim
        · have v := Nat.lt_of_succ_lt r
          exact Uniform.rewrite (Uniform.fiber M r G) g v (Same.refl v x)
            (Equal.symm g (Equal.before g e)) u
      · exact fun e => .inr ⟨i,Equal.refl g _,e⟩
    exact ⟨fun u x => (h x).symm.trans (u x),fun u x => (h x).trans (u x)⟩

end Aperture.Names.Mixed

