import OpenAggregatePrefixAdmission
import OpenTraversalPairParity

/-! Exact paired comparator parity on the actual complete aggregate
prefix receipt, including the ordinal-sum wrappers. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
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
local notation "tag" => ModelAddress.tag
attribute [local irreducible] arityM addressM receiptM openStageTraversal relabelM flatLabelPR openValidReceipt

theorem stageFlatPair {g b : Nat} {w z r s a c u v : Q B}
    (hr : PairRanks w z r s)
    (ha : StageFlatM g b (Packed.Rows.width w) a u)
    (hb : StageFlatM g b (Packed.Rows.width z) c v) :
    PairAt w z r s a c := by
  obtain ⟨t,ht,ha⟩:=ha
  obtain ⟨p,hp,hb⟩:=hb
  rw [ht] at hp
  have e : t=p := Option.some.inj hp
  have ce : TraversalPathHost.code t=TraversalPathHost.code p := congrArg TraversalPathHost.code e
  rw [←ce] at hb
  apply pairParity (q:=L (TraversalPathHost.code t)) hr
  · exact ⟨u,((leastModel openValidReceipt _ _).mp ha).1⟩
  · exact ⟨v,((leastModel openValidReceipt _ _).mp hb).1⟩

theorem prefixPair {g n : Nat} {w z r s a b u v : Q B}
    (hr : PairRanks w z r s)
    (ha : PrefixReceiptData g n (Packed.Rows.width w) a u)
    (hb : PrefixReceiptData g n (Packed.Rows.width z) b v) :
    PairAt w z r s a b := by
  obtain ⟨na,npa,pta,oa,left⟩:=ha
  obtain ⟨nb,npb,ptb,ob,right⟩:=hb
  unfold PairAt
  rcases left with ⟨ta,za,_⟩|⟨ta,_,tna,ba⟩ <;> rcases right with ⟨tb,zb,_⟩|⟨tb,_,tnb,bb⟩
  · rw [relabelLeft na ta,relabelLeft nb tb,relabelLeft na ta,relabelLeft nb tb]
    apply pairLeft
    rw [relabelIndexed npa pta oa,relabelIndexed npb ptb ob,relabelIndexed npa pta oa,relabelIndexed npb ptb ob,
      za,zb,relabelUnit,relabelUnit,relabelUnit,relabelUnit]
    exact pairIndexed _ _ _ _ _ _ oa ob (fun _=>pairUnit)
  · rw [relabelLeft na ta,relabelRight nb tb,relabelLeft na ta,relabelRight nb tb]
    exact pairCross _ _ _ _
  · rw [relabelRight na ta,relabelLeft nb tb,relabelRight na ta,relabelLeft nb tb]
    exact pairReverseCross _ _ _ _
  · rw [relabelRight na ta,relabelRight nb tb,relabelRight na ta,relabelRight nb tb]
    apply pairRight
    rw [relabelIndexed npa pta oa,relabelIndexed npb ptb ob,relabelIndexed npa pta oa,relabelIndexed npb ptb ob]
    apply pairIndexed _ _ _ _ _ _ oa ob
    intro e
    rcases ba with ⟨aTag,i,hi,ei,hstage⟩|⟨aTag,az,_⟩ <;>
      rcases bb with ⟨bTag,j,hj,ej,hother⟩|⟨bTag,bz,_⟩
    · rw [relabelLeft tna aTag,relabelLeft tnb bTag,relabelLeft tna aTag,relabelLeft tnb bTag]
      apply pairLeft
      have he : i=j := Packed.litInjective i j (ei.symm.trans ((congrArg half e).trans ej))
      rw [←he] at hother
      exact stageFlatPair hr hstage hother
    · rw [relabelLeft tna aTag,relabelRight tnb bTag,relabelLeft tna aTag,relabelRight tnb bTag]
      exact pairCross _ _ _ _
    · rw [relabelRight tna aTag,relabelLeft tnb bTag,relabelRight tna aTag,relabelLeft tnb bTag]
      exact pairReverseCross _ _ _ _
    · rw [relabelRight tna aTag,relabelRight tnb bTag,relabelRight tna aTag,relabelRight tnb bTag,
        az,bz,relabelUnit,relabelUnit,relabelUnit,relabelUnit]
      exact pairRight pairUnit

theorem flatPair {g n : Nat} {w z r s a b : Q B} (hr : PairRanks w z r s)
    (ha : at1 (flatLabelPR g n) a=O) (hb : at1 (flatLabelPR g n) b=O)
    (hw : Packed.Rows.width w=arityM a) (hz : Packed.Rows.width z=arityM b) :
    PairAt w z r s (addressM a) (addressM b) :=
  prefixPair hr (hw.symm ▸ (flatLabelSound g n a ha).1) (hz.symm ▸ (flatLabelSound g n b hb).1)

#print axioms flatPair
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
