import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.RootEffective
import OrdinalAnalysisAdaptersAggregateClock436.NumericClockEmbedding
import OrdinalAnalysisAdaptersAggregate436.CertifiedPositionSearch
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis OrderFormation
open Aperture.Bridge Aperture.Code Aperture.KB
open Aperture.Batch (encode decode decoded)
open ReceiptSyntax

def positionSearchGuard (v a r : Nat) : Bool :=
  test admissionPairPR r (admissionTaskCode v a)==1

theorem positionSearchGuardPrim (v : Nat) : Primrec₂ (positionSearchGuard v) := by
  have h : Primrec (fun p : Nat×Nat=>admissionTaskCode v p.1) := by
    unfold admissionTaskCode tagged
    exact Primrec.nat_add.comp
      (Aperture.ComputabilityBridge.pairPrim.comp (Primrec.const 0)
        (Aperture.ComputabilityBridge.pairPrim.comp (Primrec.const v) Primrec.fst)) (Primrec.const 1)
  exact (Primrec.beq.comp ((Aperture.ComputabilityBridge.binaryPrim admissionPairPR).comp Primrec.snd h) (Primrec.const 1)).to₂

def positionSearchPart (v a : Nat) : Part Nat :=
  (Nat.rfind (fun r=>Part.some (positionSearchGuard v a r))).map (encode a)

theorem positionSearchPartrec (v : Nat) : Partrec (positionSearchPart v) := by
  exact Partrec.map (Partrec.rfind (show Partrec₂ (fun a r=>Part.some (positionSearchGuard v a r)) from (positionSearchGuardPrim v).to_comp))
    Aperture.ComputabilityBridge.pairPrim.to_comp

theorem positionSearchCodeExists (v : Nat) : ∃ c : RCode,∀ a,c.eval a=positionSearchPart v a := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp (positionSearchPartrec v))
  exact ⟨c,congrFun hc⟩

theorem positionSearchPartCorrect {v : Value} {a : Nat}
    (h : NumericAdmits v a) :
    ∃ m,m∈positionSearchPart (valueCode (eraseVal v)) a ∧
      unary (positionValidPR (valueCode (eraseVal v))) m=1 ∧ (decode m).1=a := by
  let q:=valueCode (eraseVal v)
  obtain ⟨r,hr⟩:=admissionCandidateExists h
  obtain ⟨r',h',_⟩ := Nat.rfind_min' (p:=positionSearchGuard q a) (m:=r) (by simp [positionSearchGuard,q,hr])
  have least : test (leastAccept admissionPairPR) r' (admissionTaskCode q a)=1 := by
    apply (leastAcceptExact _ _ _).mpr
    constructor
    · have h₁ := Nat.rfind_spec h'
      simpa [positionSearchGuard] using h₁
    · intro k hk hbad
      have h₂ := Nat.rfind_min h' hk
      simp [positionSearchGuard,hbad] at h₂
  have hv : unary (positionValidPR q) (encode a r')=1 := by
    rw [positionValidExact]
    simp only [decoded,admissionSyntaxValid h,true_and]
    exact least
  exact ⟨encode a r',Part.mem_map (encode a) h',hv,by simp [decoded]⟩

/-- True recursive (not merely host-selected) embedding into the canonical
least-receipt presentation of the actual independently generated finite
operator aggregate. The proof uses one fixed code for each fixed grade
and width, with totality on all natural source codes. -/
theorem fixedClockRecursiveReceiptEmbedding (g d : Nat) :
    ∃ (b : Nat) (t : Term) (r : Nat) (c : RCode) (f : Nat→Nat),
      ordinarySemanticStage g b=some t ∧
      test (leastAccept evalPairPR) r (stageTaskCode t)=1 ∧
      (∀ n,c.eval n=Part.some (f n)) ∧ Function.Injective f ∧
      (∀ n,unary (positionValidPR (receiptValue r)) (f n)=1) ∧
      ∀ i j,test (paddedReceiptBeforePR (receiptValue r)) (f i) (f j)=
        if earlier (Aperture.Graded.cap g d true) i j then 1 else 0 := by
  obtain ⟨tree,hs⟩ := fixedClockSourceAddresses g d
  obtain ⟨b,p,k,hp,hk⟩ := effectiveEveryOrderEmbeds tree
  obtain ⟨ht,he,hm,hrep,hwf⟩ := ordinaryStageAddresses hp
  obtain ⟨r,hr⟩ := stageLeastReceipt he
  have hcode := stageReceiptOutput he hr
  obtain ⟨pCode,hpCode⟩ := positionSearchCodeExists (valueCode (eraseVal (potentialValue p)))
  obtain ⟨hCode,hhCode⟩ := literalUnaryCode (fixedHistoryAddressPR g d)
  let c := Nat.Partrec.Code.comp pCode (.comp k hCode)
  let x := paddedHistoryAddress (Aperture.Graded.cap g d true)
  have ha (n : Nat) : ∃ y,Admits (potentialValue p) y ∧ y.code∈k.eval (x n).code := hk.total _ (hs n)
  let y := fun n=>Classical.choose (ha n)
  have hy (n : Nat) : Admits (potentialValue p) (y n) ∧ (y n).code∈k.eval (x n).code := Classical.choose_spec (ha n)
  have hpos (n : Nat) : ∃ m,m∈positionSearchPart (valueCode (eraseVal (potentialValue p))) (y n).code ∧
      unary (positionValidPR (valueCode (eraseVal (potentialValue p)))) m=1 ∧ (decode m).1=(y n).code :=
    positionSearchPartCorrect ⟨y n,Address.decodeCode _,(hy n).1⟩
  let f := fun n=>Classical.choose (hpos n)
  have hf (n : Nat) : f n∈positionSearchPart (valueCode (eraseVal (potentialValue p))) (y n).code ∧
      unary (positionValidPR (valueCode (eraseVal (potentialValue p)))) (f n)=1 ∧ (decode (f n)).1=(y n).code := Classical.choose_spec (hpos n)
  refine ⟨b,ordinaryWrap p.term,r,c,f,ht,hr,?_,?_,?_,?_⟩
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
    exact ((hf i).2.2).symm.trans ((congrArg (fun m=>(decode m).1) e).trans (hf j).2.2)
  · intro n
    rw [hcode]
    exact (hf n).2.1
  · intro i j
    rw [hcode]
    have ho : Address.before (x i) (x j)=Address.before (y i) (y j) := hk.exact _ _ _ _ (hs i) (hs j) (hy i).1 (hy j).1 (hy i).2 (hy j).2
    have hx : paddedReceiptLT (valueCode (eraseVal (potentialValue p))) (f i) (f j) ↔
        earlier (Aperture.Graded.cap g d true) i j=true := by
      unfold paddedReceiptLT
      simp [(hf i).2.1,(hf j).2.1,(hf i).2.2,(hf j).2.2,Address.numericBeforeExact,←ho,x,paddedHistoryBefore]
    have htest := (paddedReceiptBeforeExact _ _ _).trans hx
    rcases paddedReceiptComparisonBit (valueCode (eraseVal (potentialValue p))) (f i) (f j) with h|h
    · have hn : ¬earlier (Aperture.Graded.cap g d true) i j=true := fun q=>by have e:=htest.mpr q;omega
      simp [h,hn]
    · rw [h]
      simp [htest.mp h]

#print axioms positionSearchPartCorrect
#print axioms fixedClockRecursiveReceiptEmbedding
end NativeLongAsk.OrderSemantic
