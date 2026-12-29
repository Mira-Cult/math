import FiniteOrderAnalysis.Internal.ApertureDiagramPathStep

/-! A *single* trajectory through all model times for a total
deterministic definable update. Its coordinates remain at their own
sorts. This does not use dependent choice for branching updates. -/
namespace Aperture.Names.Mixed
open Z3Source Z3Source.Diagram
variable {k : Nat} {M : Henkin k} {E : Step k} {A G : Slots k}

def Run (M : Henkin k) (E : Step k) (A G : Slots k) :=
  ∀ n B, Read M G n B ↔ Reach M E A n B

theorem trajectory (M : Henkin k) (g : 2 ≤ k) (r : Rule M E)
    (t : ∀ n B, ∃ C, E n B C) (d : Determinate M E) (A : Slots k) :
    ∃ G, Run M E A G := by
  let R (j : Keys k) (x : Ob (signature k j)) (n : NumTm) :=
    ∃ B, Reach M E A n B ∧ Member M (signature k j) x (B j)
  have u (j : Keys k) : Uniform M (signature k j) (R j) := by
    intro Y a x n b v w
    refine Form.someSlots (F := fun B y => Reach M E A (n y) B ∧
      Member M (signature k j) (x y) (B j)) ?_
    intro Z f i l B p
    have h := l.rich b
    exact Form.conj (Form.reach g r h (Fields.fixed h _ A) (l w) p)
      (Form.mem M (fits j) (l v) (p j))
  have l (j : Keys k) : ∃ F, ∀ x n, Fiber M (signature k j) F x n ↔ R j x n := by
    obtain ⟨F,h,_⟩ := Uniform.graph (u j) g (fits j)
    exact ⟨F,h⟩
  obtain ⟨G,h⟩ := bundle l
  have a (n B) (p : Reach M E A n B) : Read M G n B := by
    intro j x
    rw [h]
    refine ⟨?_,fun v => ⟨B,p,v⟩⟩
    rintro ⟨C,q,v⟩
    exact Member.replace (fits j) (uniqueStage M g r d A n C B q p j) v
  refine ⟨G,fun n B => ⟨?_,a n B⟩⟩
  intro e
  obtain ⟨C,f⟩ := iteration M g r t A n
  exact f.change ((a n C f).agree e)

theorem Run.start (g : 2 ≤ k) (h : Run M E A G) : Read M G .zero A :=
  (h _ _).mpr (starts M g E A)

theorem Run.transition (g : 2 ≤ k) (r : Rule M E) (h : Run M E A G) (n : NumTm) :
    ∃ B C, Read M G n B ∧ Read M G n.succ C ∧ E n B C := by
  obtain ⟨D,e⟩ := reading M G n.succ
  obtain ⟨B,C,p,l,w⟩ := (nextStage g r).mp ((h _ _).mp e)
  exact ⟨B,C,(h _ _).mpr p,fun j => Row.retarget (fits j) (e j) (w.symm j),l⟩

theorem Run.determines (g : 2 ≤ k) (r : Rule M E) (d : Determinate M E)
    {H : Slots k} (u : Run M E A G) (v : Run M E A H)
    (n : NumTm) {B C : Slots k} (p : Read M G n B) (q : Read M H n C) : Agree M B C :=
  uniqueStage M g r d A n B C ((u _ _).mp p) ((v _ _).mp q)

end Aperture.Names.Mixed
