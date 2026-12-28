import OrdinalAnalysis.Spec

set_option autoImplicit false
namespace OrdinalAnalysis

universe u v w

/-- A representation-neutral exact supremum, applicable to a preorder
of rank representatives: every upper bound of the family is precisely
an upper bound of the nominated supremum. No linear or conventional
ordinal notation is assumed. -/
structure SupremumCalibration {Index : Type u} {Rank : Type v}
    (beforeOrEqual : Rank → Rank → Prop) (family : Index → Rank) (sup : Rank) : Prop where
  exact : ∀ upper, beforeOrEqual sup upper ↔ ∀ i, beforeOrEqual (family i) upper

/-- Rank equality by mutual comparison, not equality of codes or trees. -/
structure RankEquivalence {Rank : Type u}
    (beforeOrEqual : Rank → Rank → Prop) (left right : Rank) : Prop where
  forward : beforeOrEqual left right
  backward : beforeOrEqual right left

/-- Exhaustion of a strict rank cut by actual representatives. This is
relative to the independently specified comparison and position map. -/
structure CutExhaustion {Index : Type u} {Rank : Type v}
    (strict equivalent : Rank → Rank → Prop) (position : Index → Rank)
    (ceiling : Rank) : Prop where
  exact : ∀ r, strict r ceiling ↔ ∃ i, equivalent r (position i)

/-- A family of actual accepted object proofs of independently given
formulas, in Prop. This is not a computable proof-data production claim. -/
structure ProofFamily {Index : Type u} {Formula : Type v} {Proof : Type w}
    (accepted : Proof → Formula → Prop) (formula : Index → Formula) : Prop where
  existsProof : ∀ i, ∃ p, accepted p (formula i)

end OrdinalAnalysis
