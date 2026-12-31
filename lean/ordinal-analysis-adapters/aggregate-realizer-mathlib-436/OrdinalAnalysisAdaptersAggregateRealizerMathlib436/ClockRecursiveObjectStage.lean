import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.RootEffective
import OrdinalAnalysisAdaptersAggregateClock436.NumericClockEmbedding
import TraversalStageOrderIso
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis OrderFormation
open Aperture.Bridge Aperture.Code Aperture.KB
open Aperture.Batch (encode decode decoded)
open NativeLongAsk.OrderSemantic.TraversalPositionHost
open NativeLongAsk.OrderSemantic.TraversalPosition
open NativeLongAsk.OrderSemantic.TraversalPathHost
open NativeLongAsk.OrderSemantic.TraversalPath
open NativeQuery.RawSourceOrder NativeLongAsk.ReceiptProofPlan.Numeric
open Z3Source Z3Source.Diagram Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
attribute [local irreducible] leastPosition validPosition paddedPositionBefore addressComparePR

def traversalSearchGuard (q a r : Nat) : Bool :=
  test leastPosition r (encode q a)==1

theorem traversalSearchGuardPrim (q : Nat) : Primrec₂ (traversalSearchGuard q) :=
  (Primrec.beq.comp ((Aperture.ComputabilityBridge.binaryPrim leastPosition).comp Primrec.snd
    (Aperture.ComputabilityBridge.pairPrim.comp (Primrec.const q) Primrec.fst)) (Primrec.const 1)).to₂

def traversalSearchPart (q a : Nat) : Part Nat :=
  Nat.rfind (fun r=>Part.some (traversalSearchGuard q a r))

theorem traversalSearchPartrec (q : Nat) : Partrec (traversalSearchPart q) :=
  Partrec.rfind (show Partrec₂ (fun a r=>Part.some (traversalSearchGuard q a r)) from (traversalSearchGuardPrim q).to_comp)

theorem traversalSearchCodeExists (q : Nat) : ∃ c : RCode,∀ a,c.eval a=traversalSearchPart q a := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp (traversalSearchPartrec q))
  exact ⟨c,congrFun hc⟩

theorem traversalSearchPartCorrect {v : Value} {A : RelationalOrder.{0}} (h : Meaning v A)
    {t : Term} (ht : TraversalPathHost.Realizes t (eraseVal v)) {a : Address} (ha : Admits v a) :
    ∃ r,r∈traversalSearchPart (code t) a.code ∧ unary (validPosition (code t)) r=1 ∧ receiptAddr r=a.code := by
  obtain ⟨r,hr⟩ := canonExists h ht ha
  obtain ⟨r',h',_⟩ := Nat.rfind_min' (p:=traversalSearchGuard (code t) a.code) (m:=r) (by simp [traversalSearchGuard,hr])
  have h₁ : test leastPosition r' (encode (code t) a.code)=1 := by
    have e := Nat.rfind_spec h'
    simpa [traversalSearchGuard] using e
  exact ⟨r',h',validCanon h₁,leastAddr h₁⟩

/-- The effective lower now lands in the identical literal numerical
presentation which has the same-grade object finite-order-arithmetic
well-foundedness proof. This uses the actual native constructor
traversal, not comparison of semantic ordinal values. -/
theorem fixedClockRecursiveObjectStageEmbedding (g d : Nat) :
    ∃ (b : Nat) (t : Term) (q : Nat) (c : RCode) (f : Nat→Nat),
      ordinarySemanticStage g b=some t ∧ q=code (OrderTraversal.traversal t) ∧
      (∀ n,c.eval n=Part.some (f n)) ∧ Function.Injective f ∧
      (∀ n,unary (validPosition q) (f n)=1) ∧
      (∀ i j,test (paddedPositionBefore q) (f i) (f j)=
        if earlier (Aperture.Graded.cap g d true) i j then 1 else 0) ∧
      ∃ proof : Pf, infer (Ctx.empty (g+2)) proof=some ⟨[],[WO (formula (paddedPositionBefore q))]⟩ := by
  obtain ⟨tree,hs⟩ := fixedClockSourceAddresses g d
  obtain ⟨b,p,k,hp,hk⟩ := effectiveEveryOrderEmbeds tree
  obtain ⟨ht,he,hm,hrep,hwf⟩ := ordinaryStageAddresses hp
  let t := ordinaryWrap p.term
  let q := code (OrderTraversal.traversal t)
  have hreal := traversalRealizes he
  obtain ⟨pCode,hpCode⟩ := traversalSearchCodeExists q
  obtain ⟨hCode,hhCode⟩ := literalUnaryCode (fixedHistoryAddressPR g d)
  let c := Nat.Partrec.Code.comp pCode (.comp k hCode)
  let x := paddedHistoryAddress (Aperture.Graded.cap g d true)
  have ha (n : Nat) : ∃ y,Admits (potentialValue p) y ∧ y.code∈k.eval (x n).code := hk.total _ (hs n)
  let y := fun n=>Classical.choose (ha n)
  have hy (n : Nat) : Admits (potentialValue p) (y n) ∧ (y n).code∈k.eval (x n).code := Classical.choose_spec (ha n)
  have hpos (n : Nat) : ∃ m,m∈traversalSearchPart q (y n).code ∧
      unary (validPosition q) m=1 ∧ receiptAddr m=(y n).code :=
    traversalSearchPartCorrect hm hreal (hy n).1
  let f := fun n=>Classical.choose (hpos n)
  have hf (n : Nat) : f n∈traversalSearchPart q (y n).code ∧
      unary (validPosition q) (f n)=1 ∧ receiptAddr (f n)=(y n).code := Classical.choose_spec (hpos n)
  refine ⟨b,t,q,c,f,ht,rfl,?_,?_,?_,?_,?_⟩
  · intro n
    apply Part.eq_some_iff.mpr
    change f n∈((hCode.eval n).bind k.eval).bind pCode.eval
    rw [hhCode,fixedHistoryAddressPRExact]
    apply Part.mem_bind (Part.mem_bind (Part.mem_some _) (hy n).2)
    rw [hpCode]
    exact (hf n).1
  · intro i j e
    apply paddedHistoryInjective (Aperture.Graded.cap g d true)
    apply hk.injective _ _ _ _ (hs i) (hs j) (hy i).1 (hy j).1 (hy i).2 (hy j).2
    apply Address.codeInjective
    exact ((hf i).2.2).symm.trans ((congrArg receiptAddr e).trans (hf j).2.2)
  · intro n
    exact (hf n).2.1
  · intro i j
    rw [validCompare (hf i).2.1 (hf j).2.1,(hf i).2.2,(hf j).2.2,addressComparePRExact]
    have ho : Address.before (x i) (x j)=Address.before (y i) (y j) := hk.exact _ _ _ _ (hs i) (hs j) (hy i).1 (hy j).1 (hy i).2 (hy j).2
    rw [←ho,paddedHistoryBefore]
  · have eh := fixedStageStock ht
    rw [NativeLongAsk.FinitePlan.Numeric.HistoricalCodec.tmCodeExact] at eh
    exact eh
#print axioms traversalSearchPartCorrect
#print axioms fixedClockRecursiveObjectStageEmbedding
end NativeLongAsk.OrderSemantic
