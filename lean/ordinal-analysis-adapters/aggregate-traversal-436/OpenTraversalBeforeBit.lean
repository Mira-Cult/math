import OpenTraversalNormalRules
import OpenTraversalDecoratedVisibility

/-! The literal numerical traversal comparison is Boolean in each
source model, proved using internal strong numerical induction. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
open NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open NativeLongAsk.OrderSemantic.TraversalPosition NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open NativeLongAsk.FinitePlan.Numeric NativeQuery.RawSourceOrder
open Aperture.Bridge Aperture.Code Aperture.PRA
open Z3Source Z3Source.Diagram
open Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct
noncomputable section
variable {B : Base}
local notation "L" => Aperture.PRA.lit

theorem localBeforeBit (a b : Q B) (ih : ∀ u v,u<a→v<b→before u v=Z∨before u v=O) :
    before a b=Z∨before a b=O := by
  by_cases ha:a=Z
  · rw [ha,(normalUnit _).1];exact .inl rfl
  by_cases hb:b=Z
  · rw [hb,(normalUnit _).2];exact .inl rfl
  have ba:=childBounds ha
  have bb:=childBounds hb
  have h0:=ih _ _ ((praLtBridge _ _).mp ba.1) ((praLtBridge _ _).mp bb.1)
  have h2:=ih _ _ ((praLtBridge _ _).mp ba.2.2) ((praLtBridge _ _).mp bb.2.2)
  rw [beforeLocal]
  unfold localResult
  rw [ite_eq_right ha,ite_eq_right hb]
  dsimp only
  have lexBit : (if before (child0 a) (child0 b)=Z then if child0 a=child0 b then before (child1 a) (child1 b) else Z else O)=Z ∨
      (if before (child0 a) (child0 b)=Z then if child0 a=child0 b then before (child1 a) (child1 b) else Z else O)=O := by
    split
    · split
      · exact h2
      · exact .inl rfl
    · exact .inr rfl
  have indexBit : (if child0 b≤ₚ child0 a then if child0 a=child0 b then before (child1 a) (child1 b) else Z else O)=Z∨
      (if child0 b≤ₚ child0 a then if child0 a=child0 b then before (child1 a) (child1 b) else Z else O)=O := by
    split
    · split
      · exact h2
      · exact .inl rfl
    · exact .inr rfl
  split
  · split
    · exact h0
    · split
      · exact .inr rfl
      · exact .inl rfl
  · split
    · split
      · exact h0
      · exact .inl rfl
    · split
      · split
        · exact lexBit
        · exact .inl rfl
      · split
        · split
          · exact .inr rfl
          · exact .inl rfl
        · split
          · split
            · exact lexBit
            · exact .inl rfl
          · split
            · split
              · exact indexBit
              · exact .inl rfl
            · exact .inl rfl

def BeforeBitBound (n : Q B) := ∀ a b,a≤n→b≤n→before a b=Z∨before a b=O

theorem beforeBitBoundVisible : Predicate B BeforeBitBound := by
  apply allQ;apply allQ
  have h:=((root.next .nat).next .nat).next .nat
  let n:=((Term.here B base).old (s:=.nat)).old (s:=.nat)
  let a:=(Term.here B (ext .nat base)).old (s:=.nat)
  let b:=Term.here B (ext .nat (ext .nat base))
  let c:=termPRA2 addressComparePR a b
  exact Form.arr (seenLe a n) (Form.arr (seenLe b n) (Form.disj (same c (Term.fixed h Z)) (same c (Term.fixed h O))))

theorem beforeBitBound (n : Q B) : BeforeBitBound n := by
  apply strongQ beforeBitBoundVisible _ n
  intro m ih a b hma hmb
  apply localBeforeBit
  intro u v hu hv
  by_cases uv:u≤v
  · exact ih v (lt_le_trans hv hmb) u v uv (le_refl _)
  · exact ih u (lt_le_trans hu hma) u v (le_refl _) (lt_le (not_le.mp uv))

theorem beforeBit (a b : Q B) : before a b=Z∨before a b=O := by
  by_cases ab:a≤b
  · exact beforeBitBound b a b ab (le_refl _)
  · exact beforeBitBound a a b (le_refl _) (lt_le (not_le.mp ab))

theorem beforeNonzero (a b : Q B) : Less a b↔before a b=O := by
  unfold Less
  rcases beforeBit a b with e|e
  · exact ⟨fun h=>False.elim (h e),fun h=>False.elim (zeroNeOne (e.symm.trans h))⟩
  · exact ⟨fun _=>e,fun _ h=>Equations.nz _ (e.symm.trans h)⟩

#print axioms beforeNonzero
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
