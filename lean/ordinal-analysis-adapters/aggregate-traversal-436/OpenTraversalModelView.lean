import OpenTraversalModelLocal
import OpenTraversalModelReceipt
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
open NativeLongAsk.OrderSemantic.TraversalPosition
open Aperture.Bridge Aperture.Code Aperture.PRA
open NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open Z3Source Z3Source.Diagram
open Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinNumericRecursion
noncomputable section
variable {B : Base}
attribute [local irreducible] openLocalOK openCanonicalTag canonicalChild childOK testTag labelScanPR before Less openBadRow earlierAccept openGoodWord openValidReceipt

def Valid (k q a : Q B) : Prop := ∃ r, at2 openValidReceipt r (pairN q (pairN k a))=O

theorem validRows {k q a : Q B} (h : Valid k q a) :
    ∃ w i, i<widthM w ∧ Good k w ∧ qM (rowM i w)=q ∧ aM (rowM i w)=a := by
  obtain ⟨r,hr⟩ := h
  exact ⟨Aperture.PRA.F r,Aperture.PRA.G r,(validReceiptModel k r q a).mp hr⟩

attribute [local irreducible] Good earlier

theorem validOfRow {k w i : Q B} (hi : i<widthM w) (hw : Good k w) :
    Valid k (qM (rowM i w)) (aM (rowM i w)) := by
  refine ⟨pairN w i,(validReceiptModel _ _ _ _).mpr ?_⟩
  unfold ReceiptData
  rw [fstPair,sndPair]
  exact ⟨hi,hw,rfl,rfl⟩

theorem ChildData.valid {k w i q j p arity index a : Q B} (h : ChildData w i q j p arity index a)
    (hi : i<widthM w) (hw : Good k w) : Valid k (childTarget q p) a := by
  have hv := validOfRow (lt_trans h.1 hi) hw
  rw [h.2.2.1,h.2.2.2] at hv
  exact hv

theorem TailData.valid {k w i q j a : Q B} (h : TailData w i q j a)
    (hi : i<widthM w) (hw : Good k w) : Valid k q a := by
  have hv := validOfRow (lt_trans h.1 hi) hw
  rw [h.2.1,h.2.2] at hv
  exact hv

theorem rowAt {k q a : Q B} (h : Valid k q a) :
    ∃ w i, i<widthM w ∧ Good k w ∧ qM (rowM i w)=q ∧ aM (rowM i w)=a ∧
      OpenTag q (oM (rowM i w)) ∧ RowCase k w i (rowM i w) := by
  obtain ⟨w,i,hi,hw,eq,ea⟩ := validRows h
  obtain ⟨ht,hc⟩ := localCheck (goodRow hw hi)
  exact ⟨w,i,hi,hw,eq,ea,eq ▸ ht,hc⟩

#print axioms goodRow
#print axioms validReceiptModel
#print axioms rowAt
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal

set_option autoImplicit false
set_option maxHeartbeats 600000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
open NativeLongAsk.OrderSemantic.TraversalPosition
open NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
noncomputable section
variable {B : Base}

def ChildAt (k q arity index a : Q B) := ∃ p, Child q arity index p ∧ Valid k (childTarget q p) a

theorem ChildData.at {k w i q j p arity index a : Q B} (h : ChildData w i q j p arity index a)
    (hi : i<widthM w) (hw : Good k w) : ChildAt k q arity index a := ⟨p,h.2.1,ChildData.valid h hi hw⟩

inductive PositionView (k q a : Q B) : Q B → Prop where
  | unit : a=Z → PositionView k q a (Aperture.PRA.lit 1)
  | sumLeft : a≠Z → tag a=Z → ChildAt k q (Aperture.PRA.lit 2) Z (payload a) →
      PositionView k q a (Aperture.PRA.lit 2)
  | sumRight : a≠Z → tag a=O → ChildAt k q (Aperture.PRA.lit 2) O (payload a) →
      PositionView k q a (Aperture.PRA.lit 2)
  | product : a≠Z → tag a=Aperture.PRA.lit 2 →
      ChildAt k q (Aperture.PRA.lit 2) O (child0 a) →
      ChildAt k q (Aperture.PRA.lit 2) Z (child1 a) →
      PositionView k q a (Aperture.PRA.lit 3)
  | expNil : a=expNil → (∃ p,Child q O Z p) → PositionView k q a (Aperture.PRA.lit 4)
  | expCons : a≠Z → tag a=Aperture.PRA.lit 4 →
      ChildAt k q O Z (child0 a) → Valid k q (child1 a) → ExpTailData a →
      PositionView k q a (Aperture.PRA.lit 4)
  | indexed : a≠Z → tag a=Aperture.PRA.lit 5 →
      parity (child0 a)=O → ChildAt k q (Aperture.PRA.lit 2) (half (child0 a)) (child1 a) →
      PositionView k q a (Aperture.PRA.lit 5)
  | atom : a≠Z → tag a=Aperture.PRA.lit 5 → parity (child0 a)=Z → child1 a=Z → half (child0 a)<k → PositionView k q a (Aperture.PRA.lit 6)

theorem positionView {k q a : Q B} (h : Valid k q a) :
    ∃ o, OpenTag q o ∧ PositionView k q a (Aperture.PRA.F o) := by
  obtain ⟨w,i,hi,hw,eq,ea,ht,hc⟩ := rowAt h
  refine ⟨oM (rowM i w),ht,?_⟩
  rw [←eq,←ea]
  cases hc with
  | unit t e => rw [show Aperture.PRA.F (oM (rowM i w))=Aperture.PRA.lit 1 from t]; exact .unit e
  | sumLeft t nz ta h => rw [show Aperture.PRA.F (oM (rowM i w))=Aperture.PRA.lit 2 from t]; exact .sumLeft nz ta (ChildData.at h hi hw)
  | sumRight t nz ta h => rw [show Aperture.PRA.F (oM (rowM i w))=Aperture.PRA.lit 2 from t]; exact .sumRight nz ta (ChildData.at h hi hw)
  | product t nz ta h k => rw [show Aperture.PRA.F (oM (rowM i w))=Aperture.PRA.lit 3 from t]; exact .product nz ta (ChildData.at h hi hw) (ChildData.at k hi hw)
  | expNil t e h => rw [show Aperture.PRA.F (oM (rowM i w))=Aperture.PRA.lit 4 from t]; exact .expNil e ⟨_,h⟩
  | expCons t nz ta h k ex => rw [show Aperture.PRA.F (oM (rowM i w))=Aperture.PRA.lit 4 from t]; exact .expCons nz ta (ChildData.at h hi hw) (TailData.valid k hi hw) ex
  | indexed t nz ta pa h => rw [show Aperture.PRA.F (oM (rowM i w))=Aperture.PRA.lit 5 from t]; exact .indexed nz ta pa (ChildData.at h hi hw)
  | atom t nz ta pa zz lt => rw [show Aperture.PRA.F (oM (rowM i w))=Aperture.PRA.lit 6 from t]; exact .atom nz ta pa zz lt

theorem positionViewAt {k q a o : Q B} (h : Valid k q a) (ht : OpenTag q o) :
    PositionView k q a (Aperture.PRA.F o) := by
  obtain ⟨p,hp,v⟩ := positionView h
  rw [openTagUnique hp ht] at v
  exact v

#print axioms positionView
#print axioms positionViewAt
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal

