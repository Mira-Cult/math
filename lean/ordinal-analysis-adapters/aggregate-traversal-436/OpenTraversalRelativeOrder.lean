import OpenTraversalRenamePreservation

/-! Strict order operations on admitted relative structural addresses.
No external ordinal rank enters the proof. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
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
local notation "tag" => ModelAddress.tag

def RelLess (a b : Q B) := relativeM bhComparePR a b≠Z

def RelLex (a b c d : Q B) := RelLess a c∨(a=c∧RelLess b d)

theorem relBinaryLex (t a b c d : Q B) (ht:t=L 2∨t=L 4) :
    RelLess (mkBinaryAddress t a b) (mkBinaryAddress t c d) ↔ RelLex a b c d := by
  unfold RelLex RelLess
  rw [relativeBinary _ _ _ _ _ _ ht]
  by_cases h:relativeM bhComparePR a c=Z
  · rw [ite_eq_left h]
    by_cases e:a=c
    · rw [ite_eq_left e]
      exact ⟨fun h'=>Or.inr ⟨e,h'⟩,fun h'=>h'.elim (fun ne=>(ne h).elim) And.right⟩
    · rw [ite_eq_right e]
      exact ⟨fun h'=>(h' rfl).elim,fun h'=>h'.elim (fun ne=>(ne h).elim) (fun he=>(e he.1).elim)⟩
  · rw [ite_eq_right h]
    exact ⟨fun _=>Or.inl h,fun _=>Equations.nz _⟩

theorem relIndexLex (i j a b : Q B) (hi:parity i=O) (hj:parity j=O) :
    RelLess (mkBinaryAddress (L 5) i a) (mkBinaryAddress (L 5) j b) ↔
      i<j∨(i=j∧RelLess a b) := by
  unfold RelLess
  rw [relativeOdd _ _ _ _ _ hi hj]
  by_cases h:j≤i
  · rw [ite_eq_left ((praLeBridge _ _).mpr h)]
    by_cases e:i=j
    · rw [ite_eq_left e]
      exact ⟨fun h'=>.inr ⟨e,h'⟩,fun h'=>h'.elim (fun lt=>(not_le.mpr lt h).elim) And.right⟩
    · rw [ite_eq_right e]
      exact ⟨fun h'=>(h' rfl).elim,fun h'=>h'.elim (fun lt=>(not_le.mpr lt h).elim) (fun he=>(e he.1).elim)⟩
  · rw [ite_eq_right (fun he=>h ((praLeBridge _ _).mp he))]
    exact ⟨fun _=>.inl (not_le.mp h),fun _=>Equations.nz _⟩

theorem relPointTag {A : Q B→Prop} {q a : Q B} (h : RelPoint A q a) :
    ∃ o,OpenTag q o∧RelView A q a (F o) := by
  obtain ⟨w,v,hr,hv,e⟩:=h
  obtain ⟨o,ho,_⟩:=positionView hv
  exact ⟨o,ho,relPointView ⟨w,v,hr,hv,e⟩ ho⟩

theorem relViewRange {A : Q B→Prop} {q a v : Q B} (h : RelView A q a v) :
    v=L 1∨v=L 2∨v=L 3∨v=L 4∨v=L 5∨v=L 6 := by cases h <;> simp

theorem relExpView {A : Q B→Prop} {q a k : Q B} (h : RelView A q a k) (e : k=L 4) :
    (a=expNil∧∃ p,Child q O Z p)∨
    ∃ u v,a=mkBinaryAddress (L 4) u v∧RelChildAt A q O Z u∧RelPoint A q v := by
  cases h <;> try (simp only [litEq] at e;contradiction)
  case expNil he h=>exact .inl ⟨he,h⟩
  case expCons u v he hu hv=>exact .inr ⟨u,v,he,hu,hv⟩

theorem relativeExpNilRight (a : Q B) (ha : a=expNil∨∃ u v,a=mkBinaryAddress (L 4) u v) :
    ¬RelLess a expNil := by
  unfold RelLess
  rcases ha with rfl|⟨u,v,rfl⟩ <;>
    rw [relativeLocal] <;>
    simp [relativeResult,expNilTag,expNilNZ,mkBinaryAddress,mkAddressTag,mkAddressNonzero,
      show (Z:Q B)=L 0 from rfl,litEq]

theorem relativeExpNilCross (u v : Q B) :
    RelLess expNil (mkBinaryAddress (L 4) u v) := by
  unfold RelLess
  change relativeM bhComparePR (mkAddress (L 3) Z) _≠Z
  rw [relativeExpCross]
  exact Equations.nz _

theorem relativeSumLex (a b : Q B) (ha : ∃ i u,a=mkAddress i u∧(i=Z∨i=O))
    (hb : ∃ i u,b=mkAddress i u∧(i=Z∨i=O)) :
    RelLess a b ↔ tag a<tag b∨(tag a=tag b∧RelLess (payload a) (payload b)) := by
  obtain ⟨i,u,rfl,rfl|rfl⟩:=ha
  all_goals obtain ⟨j,v,rfl,rfl|rfl⟩:=hb
  all_goals rw [mkAddressTag,mkAddressTag,mkAddressPayload,mkAddressPayload]
  · unfold RelLess
    rw [relativeLeft]
    exact ⟨fun h=>Or.inr ⟨rfl,h⟩,fun h=>h.elim (fun lt=>(not_le.mpr lt (le_refl _)).elim) And.right⟩
  · unfold RelLess
    rw [relativeSumCross]
    have lt: (Z:Q B)<O := (praLtBridge _ _).mp (leR _)
    exact ⟨fun _=>.inl lt,fun _=>Equations.nz _⟩
  · unfold RelLess
    rw [reverseCross]
    have lt: (Z:Q B)<O := (praLtBridge _ _).mp (leR _)
    exact ⟨fun h=>(h rfl).elim,fun h=>h.elim (fun l=>(not_le.mpr l (lt_le lt)).elim) (fun h=>(Equations.nz _ h.1).elim)⟩
  · unfold RelLess
    rw [relativeRight]
    exact ⟨fun h=>Or.inr ⟨rfl,h⟩,fun h=>h.elim (fun lt=>(not_le.mpr lt (le_refl _)).elim) And.right⟩

theorem expConsRelLex (a b c d : Q B) :
    RelLess (expCons a b) (expCons c d) ↔ RelLex a b c d :=
  relBinaryLex _ _ _ _ _ (Or.inr rfl)

#print axioms relativeSumLex
#print axioms relBinaryLex
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
