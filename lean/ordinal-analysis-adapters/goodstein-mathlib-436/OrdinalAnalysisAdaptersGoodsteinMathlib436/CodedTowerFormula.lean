import L2Logic.CodedWellOrder
import OrdinalAnalysisAdaptersGoodsteinMathlib436.CodedGoodstein

/-! The coded truth relation satisfies the actual no-descending-graph
L2 formula for each finite Goodstein alphabet, under the explicit
arithmetic representations of its graph predicates. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.CodedOmega L2Logic.L2 OrdinalProperties.OmegaList

theorem graphEquiv (R : Real) (f : Nat→Nat) :
    numGraph R f ↔ ∃ I, Graph R I f := by
  constructor
  · rintro ⟨I,hI⟩
    refine ⟨I,fun x y => ?_⟩
    rw [hI,graphSet]
    change f (Aperture.Batch.decode (Aperture.Batch.encode x y)).1 =
      (Aperture.Batch.decode (Aperture.Batch.encode x y)).2 ↔ _
    rw [Aperture.Batch.decoded]
  · rintro ⟨I,hI⟩
    refine ⟨I,fun p => ?_⟩
    have e := hI (unpair p).1 (unpair p).2
    have hp : pair (unpair p).1 (unpair p).2=p := Aperture.Batch.encoded p
    rw [hp] at e
    exact e

theorem codedTowerFormula {R S : Real} (h : Compositional R S)
    (c : Comprehension S R) (G : GraphFormulas R)
    (j : Nat) (a b : Assignment) (dom cmp : Form)
    (repD : ∀ I i u, holds R ((1,u)::(0,i)::a) ((0,I)::b) dom ↔ domain j u)
    (repR : ∀ I i u v, holds R ((2,v)::(1,u)::(0,i)::a) ((0,I)::b) cmp ↔ rawR v u) :
    Sat S a b (wellOrderFormula dom cmp) := by
  apply (codedWellOrder_exact h a b dom cmp (domain j) rawR repD repR).mpr
  intro I f graph legal desc
  exact codedTowerWO h c G j f ((graphEquiv R f).mpr ⟨I,graph⟩) legal desc

/-- The assignment j changes, not the formula syntax. This is the
uniform numerical satisfaction family needed for the paper's induction
on satisfaction codes. The chosen parameter variable is 4. -/
theorem uniformCodedTowerFormula {R S : Real} (h : Compositional R S)
    (c : Comprehension S R) (G : GraphFormulas R) (dom cmp : Form)
    (repD : ∀ j I i u, holds R [(1,u),(0,i),(4,j)] [(0,I)] dom ↔ domain j u)
    (repR : ∀ j I i u v, holds R [(2,v),(1,u),(0,i),(4,j)] [(0,I)] cmp ↔ rawR v u) :
    ∀ j, Sat S [(4,j)] [] (wellOrderFormula dom cmp) :=
  fun j => codedTowerFormula h c G j [(4,j)] [] dom cmp (repD j) (repR j)

#print axioms graphEquiv
#print axioms codedTowerFormula
#print axioms uniformCodedTowerFormula
end OrdinalProperties.Goodstein.Coded
