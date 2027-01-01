import NumericBHModelCrossOrder

/-! Exact simultaneous embedding of two sorted occurrence rosters into
ordinary arithmetic rank positions. This supports numeric structural
comparison in an arbitrary source model, with no host well-order. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open Aperture.PRA Aperture.Bridge Aperture.Code
open NativeLongAsk.FinitePlan.Numeric NativeLongAsk.OrderSemantic.ModelAddress
variable {M : Type} [Ops M] [Model M]

theorem rankUnionEq {w z a b : M} (h : LocalOrder w z) (ha : inUnion w z a) (hb : inUnion w z b) :
    rankUnion w z a=rankUnion w z b ↔ a=b := by
  refine ⟨?_,fun e=>congrArg (rankUnion w z) e⟩
  intro eq
  rcases h.tri a b ha hb with ab|e|ba
  · exact False.elim (Packed.notLT _ (eq ▸ (rankUnionStrict h ha hb ab)))
  · exact e
  · exact False.elim (Packed.notLT _ (eq.symm ▸ (rankUnionStrict h hb ha ba)))

def PairRanks (w z r s : M) : Prop :=
  ∀ i,i<ₚ Packed.Rows.width w→∀ j,j<ₚ Packed.Rows.width z→
    (Packed.Rows.slot i r=Packed.Rows.slot j s↔Packed.Rows.slot i w=Packed.Rows.slot j z) ∧
    (Packed.Rows.slot i r<ₚ Packed.Rows.slot j s↔lessM (Packed.Rows.slot i w) (Packed.Rows.slot j z)=O)

theorem pairRanksExact {w z : M} (h : LocalOrder w z)
    (sw : ∀ i,i<ₚ Packed.Rows.width w→∀ j,j<ₚ Packed.Rows.width w→i<ₚ j→lessM (Packed.Rows.slot i w) (Packed.Rows.slot j w)=O)
    (sz : ∀ i,i<ₚ Packed.Rows.width z→∀ j,j<ₚ Packed.Rows.width z→i<ₚ j→lessM (Packed.Rows.slot i z) (Packed.Rows.slot j z)=O) :
    PairRanks w z
      (crossRanksM actualLessPR3 (Packed.Rows.width w) w z Z)
      (crossRanksM actualLessPR3 (Packed.Rows.width z) z w Z) := by
  intro i hi j hj
  rw [crossSlotUnion h sw hi,crossSlotUnionRev h sz hj]
  have ha : inUnion w z (Packed.Rows.slot i w) := .inl ⟨i,hi,rfl⟩
  have hb : inUnion w z (Packed.Rows.slot j z) := .inr ⟨j,hj,rfl⟩
  exact ⟨rankUnionEq h ha hb,rankUnionCompare h ha hb⟩

#print axioms pairRanksExact
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
