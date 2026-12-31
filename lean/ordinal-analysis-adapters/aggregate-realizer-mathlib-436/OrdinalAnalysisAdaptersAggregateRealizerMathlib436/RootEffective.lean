import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.RootWitness
import OrdinalAnalysisAdaptersAggregate436.StageAddresses
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk Denumerable Encodable OrdinalAnalysis OrderPotential OrderFormation
open NativeLongAsk.TypeDenotation

noncomputable def witnessedRootTypes : WitnessTypeEnv := [⟨.star,witnessedI⟩]
noncomputable def witnessedRootSpecies : List WitnessSpecies :=
  [witnessedI,witnessedI,witnessedI.arrow (witnessedI.arrow witnessedI),
    witnessedI.arrow (witnessedI.arrow witnessedI),witnessedI.arrow witnessedI,
    (witnessedN.arrow witnessedI).arrow witnessedI]

theorem witnessedRootCN (e : WitnessTypeEnv) : WDenote e CN ⟨.star,witnessedN⟩ :=
  .all (fun _=>.arr (.arr (.var rfl) (.var rfl)) (.arr (.var rfl) (.var rfl)))

theorem witnessedRootContextDenote : WitnessContextDenote witnessedRootTypes primitiveContext witnessedRootSpecies :=
  .cons (.var rfl) (.cons (.var rfl)
    (.cons (.arr (.var rfl) (.arr (.var rfl) (.var rfl)))
    (.cons (.arr (.var rfl) (.arr (.var rfl) (.var rfl)))
    (.cons (.arr (.var rfl) (.var rfl))
    (.cons (.arr (.arr (witnessedRootCN witnessedRootTypes) (.var rfl)) (.var rfl)) .nil)))))

theorem witnessedRootI : WDenote witnessedRootTypes I ⟨.star,witnessedI⟩ := .var rfl

noncomputable def witnessedRootNumbers : List Nat :=
  [Encodable.encode Nat.Partrec.Code.id,Encodable.encode Nat.Partrec.Code.id,
    Encodable.encode (binaryMapOuter sumWitnessCodePrim),Encodable.encode (binaryMapOuter productWitnessCodePrim),
    Encodable.encode powerWitness,Encodable.encode sumRootWitness]

theorem witnessedRootRelated : WitnessRelatedContext witnessedRootSpecies primitiveEnv rootPotentialEnv witnessedRootNumbers :=
  .cons (witnessedIrefl ⟨_,.zero⟩) (.cons (witnessedIrefl ⟨_,.one⟩)
    (.cons witnessedPlusRelated (.cons witnessedTimesRelated (.cons witnessedPowerRelated (.cons witnessedSumRelated .nil)))))

noncomputable def witnessedRootDictionaries : List Nat := [witnessDictionaryCode effectiveGround]

theorem witnessedRootRealized (tail : List Value) :
    WitnessRealizingEnv witnessedRootTypes (.plus::tail) witnessedRootDictionaries :=
  .cons ⟨effectiveGround,rfl,rfl,effectiveGroundStable,rfl⟩ .nil

/-- Effective domination of the actual original source order by the
actual original synthesized stage: the embedding is realized by one
fixed partial-recursive code, not by host choice of individual images. -/
theorem effectiveRootEmbedding {g : Nat} (t : SemanticSource g root) (p : SemanticPotential g root)
    {c : RCode} (h : WitnessMajorizes root t.term p.term c) :
    ∃ f : RCode,EffectiveAddressEmbedding (sourceValue t) (potentialValue p) f := by
  obtain ⟨a,b,k,ha,hb,hk,hr⟩ := h witnessedRootTypes witnessedRootSpecies
    primitiveEnv rootPotentialEnv (.plus::primitiveEnv) witnessedRootDictionaries witnessedRootNumbers witnessedI
    rfl witnessedRootContextDenote witnessedRootI witnessedRootRelated (witnessedRootRealized primitiveEnv)
  have ea := Run.unique ha (sourceEval t)
  have eb := Run.unique hb (potentialEval p)
  rw [ea,eb] at hr
  exact ⟨ofNat RCode k,hr.2.2⟩

theorem effectiveEveryOrderEmbeds {g : Nat} (t : Aggregate.Tree (formation g) root) :
    ∃ b p f,(semanticAlgebra g).synth b b root=some p ∧ 
      EffectiveAddressEmbedding (sourceValue ((semanticAlgebra g).evaluateTree t)) (potentialValue p) f := by
  obtain ⟨b,p,c,hp,hq⟩ := effectiveFormationMajorized t
  obtain ⟨f,hf⟩ := effectiveRootEmbedding _ _ hq
  exact ⟨b,p,f,hp,hf⟩

#print axioms witnessedRootRelated
#print axioms effectiveRootEmbedding
#print axioms effectiveEveryOrderEmbeds
end NativeLongAsk.OrderSemantic
