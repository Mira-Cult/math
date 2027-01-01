import OpenAggregateRelativePrefix

/-! Actual canonical trace admission implies membership in the
source-visible finite prefix on its actual atom roster. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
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
attribute [local irreducible] arityM addressM receiptM openStageTraversal relabelM flatLabelPR openValidReceipt
local notation "L" => Aperture.PRA.lit
local notation "tag" => ModelAddress.tag

theorem flatPrefixPoint {A : Q B→Prop} (g n : Nat) (r w : Q B)
    (h : at1 (flatLabelPR g n) r=O) (hr : Roster A w)
    (hw : Packed.Rows.width w=arityM r) :
    PrefixPoint A g n (relabelM (addressM r) w) := by
  obtain ⟨pre,_⟩ := flatLabelSound g n r h
  change PrefixReceiptData g n (arityM r) (addressM r) (receiptM r) at pre
  obtain ⟨nz,pnz,pt,odd,rest⟩:=pre
  rcases rest with ⟨ta,tz,_⟩|⟨ta,⟨b,hb,eb⟩,tnz,block⟩
  · apply Or.inl
    refine ⟨_,relabelLeft nz ta,child0 (payload (addressM r)),odd,?_⟩
    rw [relabelIndexed pnz pt odd,tz,relabelUnit]
  · apply Or.inr
    refine ⟨_,relabelRight nz ta,child0 (payload (addressM r)),_,b,hb,eb,odd,
      relabelIndexed pnz pt odd,?_⟩
    rcases block with ⟨tt,j,hj,ej,body⟩|⟨tt,pz,_⟩
    · have be : b=j := Packed.litInjective b j (eb.symm.trans ej)
      rw [←be] at body
      apply Or.inl
      refine ⟨_,relabelLeft tnz tt,?_⟩
      obtain ⟨t,ht,hl⟩:=body
      refine ⟨t,ht,w,_,hr,?_,rfl⟩
      rw [hw]
      refine ⟨receiptM r,?_⟩
      rw [HistoricalCodec.tmCodeExact]
      exact ((leastModel openValidReceipt _ _).mp hl).1
    · apply Or.inr
      rw [relabelRight tnz tt,pz,relabelUnit]

#print axioms flatPrefixPoint
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
