import FiniteOrderAnalysis.Internal.ApertureDiagramPath

/-! One-step inversion of an arbitrary internal finite history, and
single-valuedness with explicit extensional determinacy. -/
namespace Aperture.Names.Mixed
open Z3Source Z3Source.Diagram
variable {k : Nat} {M : Henkin k} {E : Step k} {A B C D H : Slots k} {n : NumTm}
  {Y : Type} {a : Y → Assign.Map}

def Agree (M : Henkin k) (A B : Slots k) :=
  ∀ j, Same M (.set (signature k j)) (A j) (B j)

theorem Agree.symm (h : Agree M A B) : Agree M B A :=
  fun j => Same.symm (fits j) (h j)

theorem Agree.trans (h : Agree M A B) (d : Agree M B C) : Agree M A C :=
  fun j => Same.trans (fits j) (h j) (d j)

theorem Form.agree (M : Henkin k) {A B : Y → Slots k}
    (u : Fields a (signature k) A) (v : Fields a (signature k) B) :
    Form M a (fun y => Agree M (A y) (B y)) :=
  Form.finite (F := fun j y => Same M (.set (signature k j)) (A y j) (B y j))
    (fun j => Form.eq M (s := .set (signature k j)) (fits j) (u j) (v j))

theorem Read.agree (h : Read M H n A) (d : Read M H n B) : Agree M A B :=
  Read.unique h d

theorem Reach.change (h : Reach M E A n B) (d : Agree M B C) : Reach M E A n C := by
  obtain ⟨H,t,u⟩ := h
  exact ⟨H,t,fun j => Row.retarget (fits j) (u j) (d j)⟩

theorem peel (M : Henkin k) (g : 2 ≤ k) (H : Slots k) :
    ∃ G, ∀ i A, Read M G i A ↔ Read M H i.succ A := by
  have l (j : Keys k) : ∃ G, ∀ i A,
      Row M (signature k j) G i A ↔ Row M (signature k j) (H j) i.succ A := by
    have f : Uniform M (signature k j) (fun x n => Fiber M (signature k j) (H j) x n.succ) :=
      fun h a b => Uniform.fiber M (fits j) (H j) h a (Atom.next b)
    obtain ⟨G,w,_⟩ := f.graph g (fits j)
    exact ⟨G,fun i A => forall_congr' fun x => iff_congr (w x i) Iff.rfl⟩
  obtain ⟨G,h⟩ := bundle l
  exact ⟨G,fun i A => forall_congr' fun j => h j i (A j)⟩

theorem firstStage (g : 2 ≤ k) : Reach M E A .zero B ↔ Agree M A B := by
  refine ⟨?_,fun h => (starts M g E A).change h⟩
  rintro ⟨_,p,w⟩
  exact p.1.agree w

theorem nextStage (g : 2 ≤ k) (r : Rule M E) :
    Reach M E A n.succ B ↔
      ∃ C D, Reach M E A n C ∧ E n C D ∧ Agree M D B := by
  refine ⟨?_,fun ⟨_,_,p,v,e⟩ => (advance g r p v).change e⟩
  rintro ⟨H,p,w⟩
  obtain ⟨C,D,c,d,e⟩ := p.2 _ _ (startOffset M g n)
  obtain ⟨G,t⟩ := peel M g H
  refine ⟨C,D,⟨G,⟨(t _ _).mpr p.1,?_⟩,(t _ _).mpr c⟩,e,d.agree w⟩
  intro i j h
  obtain ⟨X,Y,u,v,q⟩ := p.2 _ _ ((offsetStep M g i j n).mpr h)
  exact ⟨X,Y,(t _ _).mpr u,(t _ _).mpr v,q⟩

def Determinate (M : Henkin k) (E : Step k) :=
  ∀ {n A B C D}, Agree M A B → E n A C → E n B D → Agree M C D

theorem uniqueStage (M : Henkin k) (g : 2 ≤ k) (r : Rule M E)
    (d : Determinate M E) (A : Slots k) : ∀ n B C,
      Reach M E A n B → Reach M E A n C → Agree M B C := by
  have h : Test M .nat (fun n => ∀ B C, Reach M E A n B → Reach M E A n C → Agree M B C) := by
    refine Form.forSlots (a := ext .nat base) (F := fun B t =>
      ∀ C, Reach M E A t.1 B → Reach M E A t.1 C → Agree M B C) ?_
    intro Z b j l B u
    refine Form.forSlots (F := fun C t =>
      Reach M E A (j t).1 (B t) → Reach M E A (j t).1 C → Agree M (B t) C) ?_
    intro W f i v C w
    have q := v.rich (l.rich (root.next _))
    have z := Fields.fixed q (signature k) A
    have x := v (l (Atom.fresh _ _))
    exact Form.arr (Form.reach g r q z x (u.pull v))
      (Form.arr (Form.reach g r q z x w) (Form.agree M (u.pull v) w))
  apply Test.induct g h
  · intro B C u v
    exact ((firstStage g).mp u).symm.trans ((firstStage g).mp v)
  · intro n ih B C u v
    obtain ⟨b,x,q,w,s⟩ := (nextStage g r).mp u
    obtain ⟨c,y,p,t,l⟩ := (nextStage g r).mp v
    exact s.symm.trans ((d (ih b c q p) w t).trans l)

end Aperture.Names.Mixed
