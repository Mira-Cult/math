import OpenTraversalModelDecorated

/-! Fixed finite source formula for the relative point carrier. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
open NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open NativeLongAsk.FinitePlan.Numeric NativeQuery.RawSourceOrder
open NativeLongAsk.OrderSemantic.TraversalPosition NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open Aperture.Bridge Aperture.Code Aperture.PRA
open Z3Source Z3Source.Diagram
open Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinOrderClosure
noncomputable section
variable {B : Base}

theorem openValidSeen : TernaryVisible B Valid := by
  intro Y a k q x hr tk tq tx
  apply someQ
  have hh:=hr.next .nat
  have r:=Term.here B a
  exact (same (termPRA2 openValidReceipt r (tq.old.encode (tk.old.encode tx.old))) (Term.fixed hh O)).iffOf
    (fun y=>by rw [←pairCodeBridge,←pairCodeBridge])

theorem widthVisible : VisibleMap B (Packed.Rows.width (M:=Q B)) := by
  intro Y a w h tw
  exact termPRA1 Packed.Rows.widthCode tw

theorem slotVisible {Y : Type} {a : Y→Assign.Map} {i w : Y→Q B} (ti : Numerics.Term a i) (tw : Numerics.Term a w) :
    Numerics.Term a (fun y=>Packed.Rows.slot (i y) (w y)) := by
  have h:=termPRA2 tupleLookup ti tw
  have e : (fun y=>at2 tupleLookup (i y) (w y))=(fun y=>Packed.Rows.slot (i y) (w y)) := funext (fun y=>tupleLookupModel (i y) (w y))
  exact e ▸ h

theorem relabelVisible {Y : Type} {a : Y→Assign.Map} {v w : Y→Q B} (tv : Numerics.Term a v) (tw : Numerics.Term a w) :
    Numerics.Term a (fun y=>relabelM (v y) (w y)) := termPRA2 relabelAddressPR tv tw

theorem sortedVisible : UnaryVisible B Sorted := by
  intro Y a w h tw
  exact (same (termPRA1 orderedArgumentsPR tw) (Term.fixed h O)).iffOf
    (fun y=>orderedArgsModel (w y))

theorem rosterVisible {A : Q B→Prop} (av : UnaryVisible B A) : UnaryVisible B (Roster A) := by
  intro Y a w h tw
  apply Form.conj (sortedVisible h tw)
  apply allQ
  have rich:=h.next .nat
  have i:=Term.here B a
  exact Form.arr ((seenLt i (widthVisible rich tw.old)).iffOf (fun y=>(praLtBridge _ _).symm))
    (av rich (slotVisible i tw.old))

theorem relPointVisible {A : Q B→Prop} (av : UnaryVisible B A) :
    BinaryVisible B (RelPoint A) := by
  intro Y a q x hr tq tx
  apply someQ
  apply someQ
  have h:=(hr.next .nat).next .nat
  have w:=(Term.here B a).old (s:=.nat)
  have v:=Term.here B (ext .nat a)
  exact Form.conj (rosterVisible av h w)
    (Form.conj (openValidSeen h (widthVisible h w) tq.old.old v)
      (same (relabelVisible v w) tx.old.old))

theorem relFamilyVisible {A : Q B→Prop} (av : UnaryVisible B A) :
    TernaryVisible B (RelFamily A) := by
  intro Y a q x y h tq tx ty
  exact Form.conj (relPointVisible av h tq tx) (Form.conj (relPointVisible av h tq ty)
    ((same (termPRA2 (relativeComparePR bhComparePR) tx ty) (Term.fixed h Z)).neg))

#print axioms relFamilyVisible
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
