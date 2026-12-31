import OrdinalAnalysisAdaptersAggregate436.Generation
import OrdinalAnalysisAdaptersAggregate436.Addresses
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis OrderFormation

noncomputable def sourceAddresses {g : Nat} (a : SemanticSource g root) :
    AddressRep (sourceValue a) (sourceOrder a) :=
  Classical.choice (sourceMeaning a).addressRep

noncomputable def potentialAddresses {g : Nat} (p : SemanticPotential g root) :
    AddressRep (potentialValue p) (potentialOrder p) :=
  Classical.choice (potentialMeaning p).addressRep

/-- Same host order embedding, conjugated by exact finite-address
isomorphisms. No effectiveness of the selected embedding is asserted. -/
noncomputable def addressEmbedding {v w : Value} {A B : RelationalOrder.{0}}
    (a : AddressRep v A) (b : AddressRep w B) (e : RelationalEmbedding A B) :
    RelationalEmbedding a.order b.order := by
  let inv : RelationalEmbedding a.order A :=
    { embed := a.inverse
      injective := by
        intro x y h
        have q := congrArg a.embedding.embed h
        simpa [a.inverseSpec] using q
      exact := by
        intro x y
        have h := a.embedding.exact (a.inverse x) (a.inverse y)
        simpa [a.inverseSpec] using h.symm }
  exact RelationalEmbedding.comp inv (RelationalEmbedding.comp e b.embedding)

theorem everyAddressOrderEmbeds {g : Nat} (t : Aggregate.Tree (formation g) root) :
    ∃ b p, (semanticAlgebra g).synth b b root=some p ∧
      Nonempty (RelationalEmbedding (sourceAddresses ((semanticAlgebra g).evaluateTree t)).order
        (potentialAddresses p).order) := by
  obtain ⟨b,p,hp,⟨e⟩⟩ := everyOrderEmbeds t
  exact ⟨b,p,hp,⟨addressEmbedding _ _ e⟩⟩

theorem sourceAddressesWF {g : Nat} (a : SemanticSource g root) :
    WellFounded (sourceAddresses a).order.lt :=
  (sourceAddresses a).wf (sourceOrderWF a)

theorem potentialAddressesWF {g : Nat} (p : SemanticPotential g root) :
    WellFounded (potentialAddresses p).order.lt :=
  (potentialAddresses p).wf (potentialOrderWF p)

/-- The actual ordinary stage evaluator has the exact same uniform
finite address order, not a recalibrated associated ordering. -/
theorem ordinaryStageAddresses {g b : Nat} {p : SemanticPotential g root}
    (h : (semanticAlgebra g).synth b b root=some p) :
    ordinarySemanticStage g b=some (ordinaryWrap p.term) ∧
    Eval (ordinaryWrap p.term) primitiveEnv (potentialValue p) ∧
    Meaning (potentialValue p) (potentialOrder p) ∧
    Nonempty (AddressRep (potentialValue p) (potentialOrder p)) ∧
    WellFounded (potentialAddresses p).order.lt := by
  have e := ordinarySemanticStageMeaning h
  exact ⟨e.1,e.2.1,e.2.2,⟨potentialAddresses p⟩,potentialAddressesWF p⟩

#print axioms everyAddressOrderEmbeds
#print axioms ordinaryStageAddresses
end NativeLongAsk.OrderSemantic