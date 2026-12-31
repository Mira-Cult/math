import OrdinalAnalysis.AggregateEnumeration
import OrdinalAnalysisAdaptersAggregateClock436.ClockSourceShape
import ArithmeticCoding.CertifiedSearch
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis OrderFormation
open NativeQuery.NativeAnnotationErasure
open Aperture.Code

/-- Search only for the finite placement of an externally supplied input
expression. The independent aggregate stage is still formed by its
original uniform order-operator synthesis, not by this enumeration. -/
def shapeMatch (g b : Nat) (t : NativeQuery.NativeAnnotationErasure.Shape)
    (d : Aggregate.Derivation (formation g) b b root) : Bool :=
  decide (shape (treeTerm d.tree)=t)

def boundedShapeHit (g b : Nat) (t : NativeQuery.NativeAnnotationErasure.Shape) :
    Option (Aggregate.Derivation (formation g) b b root) :=
  (Aggregate.derivationChoices (formation g) b b root).find? (shapeMatch g b t)

theorem shapeHitComplete {g : Nat} {t : NativeQuery.NativeAnnotationErasure.Shape}
    (h : ∃ tree : Aggregate.Tree (formation g) root,shape (treeTerm tree)=t) :
    ∃ b,(boundedShapeHit g b t).isSome=true := by
  obtain ⟨tree,ht⟩ := h
  obtain ⟨b,d,hd⟩ := treeBound tree
  refine ⟨b,?_⟩
  change ((Aggregate.derivationChoices (formation g) b b root).find? (shapeMatch g b t)).isSome
  exact List.find?_isSome.mpr ⟨d,Aggregate.derivationChoicesMem _ _ _ _ _,by simp [shapeMatch,hd,ht]⟩

/-- Certified unbounded numerical search with proof-erased existence. -/
def selectShapeStage (g : Nat) (t : NativeQuery.NativeAnnotationErasure.Shape)
    (h : ∃ tree : Aggregate.Tree (formation g) root,shape (treeTerm tree)=t) : Nat :=
  leastSearch (fun b=>(boundedShapeHit g b t).isSome) (shapeHitComplete h)

theorem selectShapeStageSome (g : Nat) (t : NativeQuery.NativeAnnotationErasure.Shape)
    (h : ∃ tree : Aggregate.Tree (formation g) root,shape (treeTerm tree)=t) :
    (boundedShapeHit g (selectShapeStage g t h) t).isSome=true :=
  (leastSearchCorrect _ (shapeHitComplete h)).1

def selectShapeDerivation (g : Nat) (t : NativeQuery.NativeAnnotationErasure.Shape)
    (h : ∃ tree : Aggregate.Tree (formation g) root,shape (treeTerm tree)=t) :
    Aggregate.Derivation (formation g) (selectShapeStage g t h) (selectShapeStage g t h) root :=
  (boundedShapeHit g (selectShapeStage g t h) t).get (selectShapeStageSome g t h)

theorem selectShapeDerivationExact (g : Nat) (t : NativeQuery.NativeAnnotationErasure.Shape)
    (h : ∃ tree : Aggregate.Tree (formation g) root,shape (treeTerm tree)=t) :
    shape (treeTerm (selectShapeDerivation g t h).tree)=t := by
  let b:=selectShapeStage g t h
  have e : boundedShapeHit g b t=some (selectShapeDerivation g t h) := by
    unfold selectShapeDerivation
    exact (Option.some_get _).symm
  have he := List.find?_some e
  exact of_decide_eq_true he

theorem fixedClockShapeExists (g d : Nat) :
    ∃ tree : Aggregate.Tree (formation g) root,
      shape (treeTerm tree)=padShape (compiledRoot (fixedSource g d)) := by
  obtain ⟨tree,h,_⟩ := fixedClockSourceShape g d
  exact ⟨tree,h⟩

/-- This executable function takes the original source term as data;
the equality to the nominated clock is proof-erased. The historical
reader code machine may serve that input without changing this search. -/
def clockStageFromSource (g d : Nat) (t : Term) (h : t=fixedSource g d) : Nat :=
  selectShapeStage g (padShape (compiledRoot t)) (h.symm ▸ fixedClockShapeExists g d)

def clockDerivationFromSource (g d : Nat) (t : Term) (h : t=fixedSource g d) :
    Aggregate.Derivation (formation g) (clockStageFromSource g d t h) (clockStageFromSource g d t h) root :=
  selectShapeDerivation g (padShape (compiledRoot t)) (h.symm ▸ fixedClockShapeExists g d)

theorem clockDerivationFromSourceAdmits (g d : Nat) (t : Term) (h : t=fixedSource g d) :
    ∀ n,Admits (sourceValue ((semanticAlgebra g).evaluateTree (clockDerivationFromSource g d t h).tree))
      (paddedHistoryAddress (Aperture.Graded.cap g d true) n) := by
  apply anyClockSourceShape
  rw [←h]
  exact selectShapeDerivationExact _ _ _

#print axioms selectShapeDerivationExact
#print axioms clockDerivationFromSourceAdmits
end NativeLongAsk.OrderSemantic
