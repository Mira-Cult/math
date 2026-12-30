import ArithmeticSemantics.Diagram.Semantics
import FiniteOrderAnalysis.Internal.ApertureDiagramPlane

/-! Characterize the *actual* stock proof obligation. A witness
against it is a single countable diagram with an internal descending
graph, not necessarily a descending sequence of standard numbers. -/
namespace Aperture.Names
open Bridge Formula Z3Source Z3Source.Diagram
variable {k : Nat} {M : Henkin k} {p : PR 2}

theorem iffStock (p : PR 2) (g : 2 ≤ k) :
    (∃ q : Pf, infer (Ctx.empty k) q = some ⟨[],[WO (formula p)]⟩) ↔
    (∀ M : Henkin k, Terminates M p) := by
  rw [iffHenkin (twoOrMore p g)]
  exact forall_congr' fun M => says M p ⟨Ctx.empty k, by simp [Ctx.empty], twoOrMore p g⟩

def Chain (M : Henkin k) (p : PR 2) (G : Nat) :=
  Single M G ∧ ∀ i x y, M.truth (record G i x) → M.truth (record G (.succ i) y) →
    M.truth (relation p y x)

theorem chain : (¬Terminates M p) ↔ ∃ G, Chain M p G := by
  constructor
  · intro h
    obtain ⟨G,t⟩ := Classical.not_forall.mp h
    obtain ⟨a,n⟩ := Classical.not_forall.mp t
    exact ⟨G,a,fun i x y l r => Classical.byContradiction fun b => n ⟨i,x,y,l,r,b⟩⟩
  · rintro ⟨G,a,n⟩ e
    obtain ⟨i,x,y,l,r,b⟩ := e G a
    exact b (n i x y l r)

theorem missing (p : PR 2) (g : 2 ≤ k) :
    (¬∃ q : Pf, infer (Ctx.empty k) q = some ⟨[],[WO (formula p)]⟩) ↔
    ∃ M : Henkin k, ∃ G, Chain M p G := by
  rw [iffStock p g,Classical.not_forall]
  exact exists_congr fun _ => chain

#print axioms iffStock
#print axioms missing
end Aperture.Names

