import OpenTraversalPairRanks
import OpenTraversalNormalRules
import OpenTraversalRenamePreservation

/-! Local simultaneous preservation/reflection of address equality
and strict comparison under paired roster relabeling. -/
set_option autoImplicit false
set_option maxHeartbeats 350000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
open NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open NativeLongAsk.OrderSemantic.TraversalPosition NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open NativeLongAsk.FinitePlan.Numeric NativeQuery.RawSourceOrder
open Aperture.Bridge Aperture.Code Aperture.PRA
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
noncomputable section
variable {B : Base}
local notation "L" => Aperture.PRA.lit

def PairEqv (a b u v : Q B) : Prop :=
  (a=b↔u=v) ∧ (Less a b↔RelLess u v)

theorem pairUnit : PairEqv (Z : Q B) Z Z Z := by
  unfold PairEqv Less RelLess
  rw [(normalUnit Z).1,(relativeUnit _ Z).1]
  simp

theorem pairLeft {a b u v : Q B} (h : PairEqv a b u v) :
    PairEqv (mkAddress Z a) (mkAddress Z b) (mkAddress Z u) (mkAddress Z v) := by
  refine ⟨⟨fun e=>congrArg _ (h.1.mp (mkAddressInject e).2),fun e=>congrArg _ (h.1.mpr (mkAddressInject e).2)⟩,?_⟩
  unfold Less RelLess
  rw [normalLeft,relativeLeft]
  exact h.2

theorem pairRight {a b u v : Q B} (h : PairEqv a b u v) :
    PairEqv (mkAddress O a) (mkAddress O b) (mkAddress O u) (mkAddress O v) := by
  refine ⟨⟨fun e=>congrArg _ (h.1.mp (mkAddressInject e).2),fun e=>congrArg _ (h.1.mpr (mkAddressInject e).2)⟩,?_⟩
  unfold Less RelLess
  rw [normalRight,relativeRight]
  exact h.2

theorem pairCross (a b u v : Q B) :
    PairEqv (mkAddress Z a) (mkAddress O b) (mkAddress Z u) (mkAddress O v) := by
  refine ⟨⟨fun e=>False.elim (Equations.nz _ (mkAddressInject e).1.symm),
    fun e=>False.elim (Equations.nz _ (mkAddressInject e).1.symm)⟩,?_⟩
  unfold Less RelLess
  rw [normalSumCross,relativeSumCross]

theorem pairReverseCross (a b u v : Q B) :
    PairEqv (mkAddress O a) (mkAddress Z b) (mkAddress O u) (mkAddress Z v) := by
  refine ⟨⟨fun e=>False.elim (Equations.nz _ (mkAddressInject e).1),
    fun e=>False.elim (Equations.nz _ (mkAddressInject e).1)⟩,?_⟩
  unfold Less RelLess
  rw [normalReverseSum,reverseCross]

theorem pairBinary {t a b c d u v x y : Q B} (ht : t=L 2∨t=L 4)
    (h : PairEqv a c u x) (k : PairEqv b d v y) :
    PairEqv (mkBinaryAddress t a b) (mkBinaryAddress t c d)
      (mkBinaryAddress t u v) (mkBinaryAddress t x y) := by
  refine ⟨?_,?_⟩
  · constructor <;> intro e
    · obtain ⟨_,e1,e2⟩:=mkBinaryInject e
      rw [h.1.mp e1,k.1.mp e2]
    · obtain ⟨_,e1,e2⟩:=mkBinaryInject e
      rw [h.1.mpr e1,k.1.mpr e2]
  · unfold Less RelLess
    rw [normalBinary _ _ _ _ _ ht,relativeBinary _ _ _ _ _ _ ht]
    by_cases l:Less a c
    · rw [ite_eq_right l,ite_eq_right (h.2.mp l)]
    · have r : ¬RelLess u x := fun e=>l (h.2.mpr e)
      rw [ite_eq_left (Classical.not_not.mp l),ite_eq_left (Classical.not_not.mp r)]
      by_cases eq:a=c
      · rw [ite_eq_left eq,ite_eq_left (h.1.mp eq)]
        exact k.2
      · rw [ite_eq_right eq,ite_eq_right (fun e=>eq (h.1.mpr e))]

theorem pairExpNil : PairEqv (expNil : Q B) expNil expNil expNil := by
  have e : (expNil : Q B)=mkAddress (L 3) Z:=rfl
  refine ⟨Iff.rfl,?_⟩
  have hr := relativeExpNilRight (expNil : Q B) (.inl rfl)
  unfold Less
  rw [e,normalNilSelf]
  exact ⟨fun h=>False.elim (h rfl),fun h=>False.elim (hr h)⟩

theorem pairExpCross (a b u v : Q B) :
    PairEqv expNil (mkBinaryAddress (L 4) a b) expNil (mkBinaryAddress (L 4) u v) := by
  change PairEqv (mkAddress (L 3) Z) _ (mkAddress (L 3) Z) _
  refine ⟨?_,?_⟩
  · constructor <;> intro e <;> exact False.elim (by have he:=(mkAddressInject e).1;exact (by decide : (3:Nat)≠4) (Packed.litInjective _ _ he))
  · unfold Less RelLess
    rw [normalExpCross,relativeExpCross]

theorem pairExpReverse (a b u v : Q B) :
    PairEqv (mkBinaryAddress (L 4) a b) expNil (mkBinaryAddress (L 4) u v) expNil := by
  change PairEqv _ (mkAddress (L 3) Z) _ (mkAddress (L 3) Z)
  refine ⟨?_,?_⟩
  · constructor <;> intro e <;> exact False.elim (by have he:=(mkAddressInject e).1;exact (by decide : (4:Nat)≠3) (Packed.litInjective _ _ he))
  · unfold Less RelLess
    rw [normalNilRight]
    have hr := relativeExpNilRight (mkBinaryAddress (L 4) u v) (.inr ⟨u,v,rfl⟩)
    exact ⟨fun h=>False.elim (h rfl),fun h=>False.elim (hr h)⟩

theorem pairIndexed (i j a b u v : Q B) (oi : parity i=O) (oj : parity j=O)
    (h : i=j→PairEqv a b u v) :
    PairEqv (mkBinaryAddress (L 5) i a) (mkBinaryAddress (L 5) j b)
      (mkBinaryAddress (L 5) i u) (mkBinaryAddress (L 5) j v) := by
  refine ⟨?_,?_⟩
  · constructor <;> intro e
    · obtain ⟨_,e1,e2⟩:=mkBinaryInject e
      rw [e1,(h e1).1.mp e2]
    · obtain ⟨_,e1,e2⟩:=mkBinaryInject e
      rw [e1,(h e1).1.mpr e2]
  · unfold Less RelLess
    rw [normalIndexed,relativeOdd _ _ _ _ _ oi oj]
    by_cases lt:j≤ₚ i
    · rw [ite_eq_left lt,ite_eq_left lt]
      by_cases e:i=j
      · rw [ite_eq_left e,ite_eq_left e]
        exact (h e).2
      · rw [ite_eq_right e,ite_eq_right e]
    · rw [ite_eq_right lt,ite_eq_right lt]

theorem pairAtom {a b u v : Q B} (eq : a=b↔u=v) (lt : a<ₚ b↔lessM u v=O) :
    PairEqv (mkBinaryAddress (L 5) (dbl a) Z) (mkBinaryAddress (L 5) (dbl b) Z)
      (mkBinaryAddress (L 5) (dbl u) Z) (mkBinaryAddress (L 5) (dbl v) Z) := by
  refine ⟨?_,?_⟩
  · constructor <;> intro e
    · rw [eq.mp (dblInject (mkBinaryInject e).2.1)]
    · rw [eq.mpr (dblInject (mkBinaryInject e).2.1)]
  · unfold Less RelLess
    rw [normalAtomCompare,relativeAtom,show at2 bhComparePR u v=lessM u v from rfl]
    rw [lessNonzeroIff]
    refine ⟨?_,?_⟩
    · intro nz
      have h : ¬dbl b≤ₚ dbl a := fun e=>nz (ite_eq_left e)
      have hd : dbl a<dbl b := not_le.mp (fun e=>h ((praLeBridge _ _).mpr e))
      have hab : a<b := by simpa only [halfEven] using evenHalfLT (parityEven a) (parityEven b) hd
      exact lt.mp ((praLtBridge _ _).mpr hab)
    · intro h nz
      have hab := lt.mpr h
      have hd : dbl a<ₚ dbl b := by
        unfold dbl LTh
        rw [←addSucc]
        exact leTrans (leAddRight hab _) (leAddLeft _ (leTrans (leStep _) hab))
      have nd : ¬dbl b≤ₚ dbl a := fun e=>Packed.notLT _ (leTrans hd e)
      rw [ite_eq_right nd] at nz
      exact Equations.nz _ nz

#print axioms pairBinary
#print axioms pairAtom
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
