import LeanToPRA.GraphGuard
import LeanToPRA.Examples
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Object Aperture.Bridge Aperture.Code
open scoped Aperture.PRA.Packed
set_option autoImplicit false
set_option warningAsError true
namespace LeanToPRA.FeatureTests

theorem logicOrder (M : Type) [Ops M] [Model M] (x y : M) :
    x ≤ₚ y → (x ⊕ₚ (y ⊖ₚ x) = y ∧ (S x ≠ Z ∨ y=Z)) := by
  intro h
  exact ⟨invSub x y h,.inl (Equations.nz _)⟩

pra_compile logicOrder

theorem strictOrder (M : Type) [Ops M] [Model M] (x : M) : ¬ x <ₚ x := notLT x
pra_compile strictOrder

theorem constantAndSuccessor (M : Type) [Ops M] [Model M] (x : M) :
    x ⊕ₚ lit 2 = S (S x) := by rw [lit,addS,lit,addS,lit,addZ]
pra_compile constantAndSuccessor

theorem conditionalLaw (M : Type) [Ops M] [Model M] (x y : M) :
    cond Z x y=x ∧ cond (S x) x y=y := ⟨condZ _ _,condS _ _ _⟩
pra_compile conditionalLaw

theorem mulStep (M : Type) [Ops M] [Model M] (x y : M) :
    at2 FiniteGraph.productPR (S x) y = at2 FiniteGraph.productPR x y ⊕ₚ y := by
  unfold FiniteGraph.productPR at2
  rw [Equations.recS,addE,Equations.proj,Equations.proj]
  rfl
pra_compile mulStep

theorem loopZero (M : Type) [Ops M] [Model M] (x : M) :
    at2 (iterate (.succ:PR 1)) Z x=x := by
  unfold at2 iterate
  rw [Equations.recZ,Equations.proj]
  rfl
pra_compile loopZero

theorem capture :
    (pra_formula[z,w]{forall x, exists y, z = x}).plug (.var 0)=
    pra_formula[w]{forall x, exists y, w = x} := rfl

theorem graphInvalid : FiniteGraph.read (Aperture.Batch.encode 2 0)=none := by
  unfold FiniteGraph.read
  rw [dite_eq_right]
  unfold FiniteGraph.valid
  rw [Aperture.Batch.decoded]
  change ¬FiniteGraph.WellFormed 2 (Aperture.KB.unpack 0)
  rw [Aperture.KB.unpack]
  decide
theorem invalidCode : unary FiniteGraph.graphValidPR (Aperture.Batch.encode 2 0)=0 := by decide

theorem graphExample :
    ∃ g:FiniteGraph.Graph, g.vertices=2 ∧ FiniteGraph.edgeBit g 1=1 := by
  let g : FiniteGraph.Graph := ⟨2,[0,1,0,0],by decide⟩
  exact ⟨g,rfl,rfl⟩

theorem unsupported (M : Type) [Ops M] [Model M] (f : M → M) (x : M) : f x=f x := rfl
example : True := by
  fail_if_success
    let _ : Compiled := pra_quote @unsupported
  trivial

#print axioms logicOrder_pra
#print axioms strictOrder_pra
#print axioms constantAndSuccessor_pra
#print axioms conditionalLaw_pra
#print axioms mulStep_pra
#print axioms loopZero_pra
end LeanToPRA.FeatureTests
