import OrdinalAnalysis.AggregateEnumeration
import OrdinalAnalysisAdaptersAggregate436.OpenAggregateLower
import ArithmeticCoding.CertifiedSearch

/-! Executable placement of the exact externally supplied finite
renamed term in the open aggregate grammar. The proof that it has a
formation tree is erased; the diagonal stage is selected by ordinary
finite formation enumeration and terminating least search. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis OrderFormation OrderPotential OrderGradedTyping
open Aperture.Code

def openTermMatch (g b : Nat) (t : Term)
    (d : Aggregate.Derivation (formation g) b b openRoot) : Bool :=
  decide (treeTerm d.tree=t)

def boundedOpenTermHit (g b : Nat) (t : Term) :
    Option (Aggregate.Derivation (formation g) b b openRoot) :=
  (Aggregate.derivationChoices (formation g) b b openRoot).find? (openTermMatch g b t)

theorem openTermHitComplete {g : Nat} {t : Term} (h : TreeRep g openRoot t) :
    ∃ b,(boundedOpenTermHit g b t).isSome=true := by
  obtain ⟨tree,ht⟩:=h
  obtain ⟨b,d,hd⟩:=treeBound tree
  refine ⟨b,?_⟩
  change ((Aggregate.derivationChoices (formation g) b b openRoot).find? (openTermMatch g b t)).isSome
  exact List.find?_isSome.mpr ⟨d,Aggregate.derivationChoicesMem _ _ _ _ _,by simp [openTermMatch,hd,ht]⟩

def selectOpenTermStage (g : Nat) (t : Term) (h : TreeRep g openRoot t) : Nat :=
  leastSearch (fun b=>(boundedOpenTermHit g b t).isSome) (openTermHitComplete h)

theorem selectOpenTermStageSome (g : Nat) (t : Term) (h : TreeRep g openRoot t) :
    (boundedOpenTermHit g (selectOpenTermStage g t h) t).isSome=true :=
  (leastSearchCorrect _ (openTermHitComplete h)).1

def selectOpenTermDerivation (g : Nat) (t : Term) (h : TreeRep g openRoot t) :
    Aggregate.Derivation (formation g) (selectOpenTermStage g t h) (selectOpenTermStage g t h) openRoot :=
  (boundedOpenTermHit g (selectOpenTermStage g t h) t).get (selectOpenTermStageSome g t h)

theorem selectOpenTermDerivationExact (g : Nat) (t : Term) (h : TreeRep g openRoot t) :
    treeTerm (selectOpenTermDerivation g t h).tree=t := by
  let b:=selectOpenTermStage g t h
  have e : boundedOpenTermHit g b t=some (selectOpenTermDerivation g t h) := by
    unfold selectOpenTermDerivation
    exact (Option.some_get _).symm
  have he:=List.find?_some e
  exact of_decide_eq_true he

def renamedClosedTerm (t : Term) := t.ren (skipSuffix primitiveContext.length)

theorem renamedClosedTree {g b : Nat} {p : SemanticPotential g root}
    (h : (semanticAlgebra g).synth b b root=some p) :
    TreeRep g openRoot (renamedClosedTerm (ordinaryWrap p.term)) := by
  obtain ⟨ht,_,_⟩:=ordinarySemanticStageMeaning h
  let r:=skipSuffix primitiveContext.length
  have hg := (ordinaryStageG ht).ren (Γ':=primitiveContext++[I]) r
    (by intro i a hi; rw [appendLookup]; exact hi)
  have hp:=pureRen (ordinaryWrapPure p.pure) r
  exact pureGradedTree hg hp (rootKindsOK g) (openContextTypes g)

theorem renamedClosedEval {g b : Nat} {p : SemanticPotential g root}
    (h : (semanticAlgebra g).synth b b root=some p) :
    ∃ v,Eval (renamedClosedTerm (ordinaryWrap p.term)) (primitiveEnv++[.zero]) v ∧
      RenVal (potentialValue p) v := by
  obtain ⟨_,he,_⟩:=ordinarySemanticStageMeaning h
  let r:=skipSuffix primitiveContext.length
  have hr : EnvMatch r primitiveEnv (primitiveEnv++[.zero]) := appendEnvMatch primitiveEnv .zero
  exact Run.forward he (.eval (TermMatch.ren _ r) hr)

#print axioms selectOpenTermStage
#print axioms selectOpenTermDerivationExact
end NativeLongAsk.OrderSemantic.OpenAggregate
