import PRALogic.ProofReflection
import PRALogic.Saturation

set_option autoImplicit false
namespace PRALogic.Tests.ProofReflection
open Aperture.PRA Aperture.PRA.Object Aperture.PRA.Object.Automation

def k1 : Skeleton 2 := .imp (.atom 0) (.imp (.atom 1) (.atom 0))
def k2 : Skeleton 3 :=
  .imp (.imp (.atom 0) (.imp (.atom 1) (.atom 2)))
    (.imp (.imp (.atom 0) (.atom 1)) (.imp (.atom 0) (.atom 2)))
def k3 : Skeleton 2 :=
  .imp (.imp (Skeleton.atom 1).neg (Skeleton.atom 0).neg) (.imp (.atom 0) (.atom 1))

/-- Literal current PRALogic.Hilbert k1, k2, k3 targets. Each skeleton
is independently checked over all Boolean assignments, and the result
uses object deduction constructors rather than a model-truth assumption. -/
theorem hilbertK1 (A : Theory) (Γ : List Fm) (p q : Fm) :
    Derives A Γ (.imp p (.imp q p)) := by
  pra_recipe (Skeleton.recipe (push p (push q Fin.elim0)) k1 Γ (by decide))

theorem hilbertK2 (A : Theory) (Γ : List Fm) (p q r : Fm) :
    Derives A Γ (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r))) := by
  pra_recipe (Skeleton.recipe (push p (push q (push r Fin.elim0))) k2 Γ (by decide))

theorem hilbertK3 (A : Theory) (Γ : List Fm) (p q : Fm) :
    Derives A Γ (.imp (.imp q.neg p.neg) (.imp p q)) := by
  pra_recipe (Skeleton.recipe (push p (push q Fin.elim0)) k3 Γ (by decide))

/-- Exact finite-theory shape of historical PRADerivation.byProofs.
The four source formulas and their conditional derivation are abstract,
so no joint-recorder closure is imported. -/
theorem jointByProofs (grade start step live result : Fm)
    (d : Derives (fun a => a ∈ [grade,start,step,live]) [] result)
    (gradeProof : Derives plain [] grade) (startProof : Derives plain [] start)
    (stepProof : Derives plain [] step) (liveProof : Derives plain [] live) :
    Derives plain [] result := by
  pra_recipe (rosterRecipe [grade,start,step,live] d) <;> assumption

theorem jointObligations (grade start step live result : Fm)
    (d : Derives (fun a => a ∈ [grade,start,step,live]) [] result) :
    (rosterRecipe [grade,start,step,live] d).obligations =
      [⟨[],grade⟩,⟨[],start⟩,⟨[],step⟩,⟨[],live⟩] := rfl

theorem nonTautology : (Skeleton.imp (.atom 0) (.atom 1) : Skeleton 2).check = false :=
  by decide

/-- Exact existing Consistent.witness, independently rebuilt using a
generated fresh-index contradiction recipe. -/
theorem consistentWitness {A : Theory} {Γ : List Fm}
    (h : Consistent A Γ) (p : Fm) (t : Tm) :
    ∃ Δ, Consistent A Δ ∧ Ext Γ Δ ∧ Counter Δ p t := by
  by_cases neg : Consistent A ((p.plug .zero).neg::Γ)
  · exact ⟨_,neg,.more _ _,.inl (List.mem_cons_self ..)⟩
  by_cases pos : Consistent A (p.plug t::Γ)
  · exact ⟨_,pos,.more _ _,.inr (.inl (List.mem_cons_self ..))⟩
  let k := Recipe.fresh Γ p
  refine ⟨(p.plug (.succ (.var k))).neg :: p.plug (.var k) :: Γ,?_,
    (Ext.more _ _).trans (.more _ _),.inr (.inr ⟨k,by simp,by simp⟩)⟩
  intro d
  apply h
  pra_recipe (rejectInduction Γ p t)
  · exact Classical.byContradiction neg
  · exact d
  · exact Classical.byContradiction pos

#print axioms rejectGoals
#print axioms consistentWitness
#print axioms Skeleton.derive
#print axioms Skeleton.recipe
#print axioms rosterRecipe
#print axioms hilbertK1
#print axioms hilbertK2
#print axioms hilbertK3
#print axioms jointByProofs
#print axioms jointObligations
#print axioms nonTautology
end PRALogic.Tests.ProofReflection
