import OrdinalAnalysisAdaptersAggregate436.Generation
import OrdinalAnalysis.Adapters
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersAggregate436.SemanticProfile
open OrdinalAnalysis OrdinalAnalysis.Adapters
open NativeLongAsk NativeLongAsk.OrderFormation NativeLongAsk.OrderSemantic

abbrev Carrier (g : Nat) := (fullOrder g).Carrier
abbrev FormationTree (g : Nat) := Aggregate.Tree (formation g) root

structure Target (g : Nat) where
  order : Order (Carrier g)
  cut : Nat → Carrier g → Prop

noncomputable def target (g : Nat) : Target g :=
  ⟨Aggregate.order (semanticAlgebra g) root potentialOrder,
    Aggregate.cutoff (semanticAlgebra g) root potentialOrder⟩

noncomputable def profile (g : Nat) :
    Profile ⟨"ordinary relational orders", "finite-kind impredicative aggregate (host grade " ++ toString g ++ ")",none⟩ (Target g) :=
  ⟨target g⟩

structure GenerationDictionary {g : Nat} (T : Target g) where
  generated : Capability.Notation.AggregateOperatorGeneration (semanticAlgebra g) root
    (FormationTree g) (semanticAlgebra g).evaluateTree sourceOrder potentialOrder
  orderExact : T.order = (target g).order
  cutExact : T.cut = (target g).cut

noncomputable def generationDictionary (g : Nat) : GenerationDictionary (profile g).target :=
  ⟨generation g,rfl,rfl⟩

theorem hostWF (g : Nat) : WellFoundedSpec (profile g).target.order :=
  ⟨InvImage.wf Subtype.val (fullWF g)⟩

theorem initialCuts (g : Nat) : Capability.Notation.InitialSegmentExhaustion
    (profile g).target.order (profile g).target.cut :=
  fullInitialCuts g

@[instance_reducible] noncomputable def generationProvides (g : Nat) :
    Provides (profile g) GenerationDictionary :=
  provide (profile g) GenerationDictionary (generationDictionary g)

@[instance_reducible] noncomputable def wfProvides (g : Nat) :
    Provides (profile g) (fun T=>WellFoundedSpec T.order) :=
  provide (profile g) _ (hostWF g)

@[instance_reducible] noncomputable def cutsProvides (g : Nat) :
    Provides (profile g) (fun T=>Capability.Notation.InitialSegmentExhaustion T.order T.cut) :=
  provide (profile g) _ (initialCuts g)

theorem ordinaryStageTypedMeaning {g b : Nat} {t : Term}
    (h : ordinarySemanticStage g b=some t) :
    Typed [.star] primitiveContext t I ∧ Pure t ∧
    ∃ p : SemanticPotential g root, (semanticAlgebra g).synth b b root=some p ∧
      Eval t primitiveEnv (potentialValue p) ∧ Meaning (potentialValue p) (potentialOrder p) := by
  cases eq : (semanticAlgebra g).synth b b root with
  | none => simp [ordinarySemanticStage,semanticStageTerm,eq] at h
  | some p =>
    have e := ordinarySemanticStageMeaning eq
    have h' := Option.some.inj (h.symm.trans e.1)
    subst t
    exact ⟨ordinaryWrapTyped p.typed,ordinaryWrapPure p.pure,p,rfl,e.2⟩

#print axioms generationDictionary
#print axioms hostWF
#print axioms initialCuts
#print axioms ordinaryStageTypedMeaning
end OrdinalAnalysisAdaptersAggregate436.SemanticProfile