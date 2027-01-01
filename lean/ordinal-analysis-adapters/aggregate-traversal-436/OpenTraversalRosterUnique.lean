import OpenAggregateActualAccessibility
import OpenTraversalRelativeTotal

/-! Two strictly sorted source rosters with the same occurrence set
are identical packed numerical words, including nonstandard widths. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
open NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open NativeLongAsk.FinitePlan.Numeric NativeQuery.RawSourceOrder
open Aperture.Bridge Aperture.Code Aperture.PRA
open Z3Source Z3Source.Diagram
open Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinBHLinearity
noncomputable section
variable {B : Base}
attribute [local irreducible] Packed.Rows.slot Packed.Rows.width

def Occurs (w a : Q B) := ∃ i,i<ₚ Packed.Rows.width w∧Packed.Rows.slot i w=a

def SlotAgreement (w z i : Q B) := i<ₚ Packed.Rows.width w→i<ₚ Packed.Rows.width z→
  Packed.Rows.slot i w=Packed.Rows.slot i z

theorem slotAgreementSeen (w z : Q B) : Predicate B (SlotAgreement w z) := by
  have hr:=root.next .nat
  let i:=Term.here B base
  let tw:=Term.fixed hr w
  let tz:=Term.fixed hr z
  exact Form.arr ((seenLt i (widthVisible hr tw)).iffOf fun _=>(praLtBridge _ _).symm)
    (Form.arr ((seenLt i (widthVisible hr tz)).iffOf fun _=>(praLtBridge _ _).symm)
      (same (slotVisible i tw) (slotVisible i tz)))

theorem rosterSlotAgreement {w z : Q B} (lin : LocalOrder w z) (sw : Sorted w) (sz : Sorted z)
    (sameSet : ∀ a,Occurs w a↔Occurs z a) (i : Q B) : SlotAgreement w z i := by
  apply strongQ (slotAgreementSeen w z) _ i
  intro k ih hw hz
  let a:=Packed.Rows.slot k w
  let b:=Packed.Rows.slot k z
  have ha : inUnion w z a := .inl ⟨k,hw,rfl⟩
  have hb : inUnion w z b := .inr ⟨k,hz,rfl⟩
  rcases lin.tri a b ha hb with lt|eq|lt
  · obtain ⟨j,hj,ej⟩:=(sameSet a).mp ⟨k,hw,rfl⟩
    rcases sourceNatTri j k with jk|eq|kj
    · have jlt:= (praLtBridge _ _).mpr jk
      have ec:=ih j jk (leTrans jlt (leTrans (leStep _) hw)) hj
      have ls:=sw j (leTrans jlt (leTrans (leStep _) hw)) k hw jlt
      rw [ec,ej] at ls
      exact False.elim (lin.irrefl a ha ls)
    · rw [eq] at ej
      have e : b=a := ej
      exact False.elim (lin.irrefl a ha (by rw [e] at lt;exact lt))
    · have ls := sz k hz j hj ((praLtBridge _ _).mpr kj)
      rw [ej] at ls
      exact False.elim (localAsymm lin ha hb lt ls)
  · exact eq
  · obtain ⟨j,hj,ej⟩:=(sameSet b).mpr ⟨k,hz,rfl⟩
    rcases sourceNatTri j k with jk|eq|kj
    · have jlt:= (praLtBridge _ _).mpr jk
      have ec:=ih j jk hj (leTrans jlt (leTrans (leStep _) hz))
      have ls:=sz j (leTrans jlt (leTrans (leStep _) hz)) k hz jlt
      rw [←ec,ej] at ls
      exact False.elim (lin.irrefl b hb ls)
    · rw [eq] at ej
      have e : a=b := ej
      exact False.elim (lin.irrefl b hb (by rw [e] at lt;exact lt))
    · have ls := sw k hw j hj ((praLtBridge _ _).mpr kj)
      rw [ej] at ls
      exact False.elim (localAsymm lin hb ha lt ls)

theorem rosterUnique {w z : Q B} (lin : LocalOrder w z) (sw : Sorted w) (sz : Sorted z)
    (sameSet : ∀ a,Occurs w a↔Occurs z a) : w=z := by
  have agree := rosterSlotAgreement lin sw sz sameSet
  have ww : Packed.Rows.width w=Packed.Rows.width z := by
    rcases sourceNatTri (Packed.Rows.width w) (Packed.Rows.width z) with lt|eq|lt
    · let j:=Packed.Rows.width w
      have jlt := (praLtBridge _ _).mpr lt
      let x:=Packed.Rows.slot j z
      obtain ⟨i,hi,e⟩:=(sameSet x).mpr ⟨j,jlt,rfl⟩
      have iz : i<ₚ Packed.Rows.width z:=leTrans hi (leTrans (leStep _) jlt)
      have ec:=agree i hi iz
      have ls:=sz i iz j jlt hi
      rw [←ec,e] at ls
      exact False.elim (lin.irrefl x (.inr ⟨j,jlt,rfl⟩) ls)
    · exact eq
    · let j:=Packed.Rows.width z
      have jlt := (praLtBridge _ _).mpr lt
      let x:=Packed.Rows.slot j w
      obtain ⟨i,hi,e⟩:=(sameSet x).mp ⟨j,jlt,rfl⟩
      have iw : i<ₚ Packed.Rows.width w:=leTrans hi (leTrans (leStep _) jlt)
      have ec:=agree i iw hi
      have ls:=sw i iw j jlt hi
      rw [ec,e] at ls
      exact False.elim (lin.irrefl x (.inl ⟨j,jlt,rfl⟩) ls)
  apply Packed.Rows.sameRows ww
  intro i hi
  have hz : i<ₚ Packed.Rows.width z := by rw [←ww];exact hi
  exact agree i hi hz

#print axioms rosterUnique
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
