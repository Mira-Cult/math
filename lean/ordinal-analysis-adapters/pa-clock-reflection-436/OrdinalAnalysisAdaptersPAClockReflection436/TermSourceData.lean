import OrdinalAnalysisAdaptersPAClockReflection436.TermRecursiveBranches
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric PALogic.PRRepresentation
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open L2Logic.DirectGraph
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]

/-- Entire finite static source-law certificate dictionary for the raw
term proof transformer. No code depends on noncomputable choice. -/
structure TermSourceData where
  varGraph:GraphProofData varCtorPR
  zeroGraph:GraphProofData zeroCtorPR
  succGraph:GraphProofData succCtorPR
  binaryGraph:(b:Bool)→GraphProofData (binaryCtorPR b)
  varCert:Nat
  zeroCert:Nat
  succCert:Nat
  binCert:Bool→Nat
  arithCert:Bool→Nat

def TermSourceData.Valid (d:TermSourceData):Prop :=
  d.varGraph.Valid ∧ d.zeroGraph.Valid ∧ d.succGraph.Valid ∧ (∀b,(d.binaryGraph b).Valid) ∧
  test checkedPR d.varCert (encodeFormula (positionalLaw varDirectBody))=1 ∧
  test checkedPR d.zeroCert (encodeFormula (positionalLaw zeroDirectBody))=1 ∧
  test checkedPR d.succCert (encodeFormula (positionalLaw succDirectBody))=1 ∧
  (∀ b,test checkedPR (d.binCert b) (encodeFormula (positionalLaw (binaryTermDirectBody b)))=1) ∧
  (∀ b,test checkedPR (d.arithCert b) (encodeFormula (arithmeticGraphLaw b))=1)

def TermSourceData.Bounded (d:TermSourceData)(o:M):Prop :=
  d.varGraph.Bounded o ∧ d.zeroGraph.Bounded o ∧ d.succGraph.Bounded o ∧
  (∀b,(d.binaryGraph b).Bounded o) ∧
  lit (formCode (positionalLaw varDirectBody))<ₚo ∧
  lit (formCode (positionalLaw zeroDirectBody))<ₚo ∧
  lit (formCode (positionalLaw succDirectBody))<ₚo ∧
  (∀b,lit (formCode (positionalLaw (binaryTermDirectBody b)))<ₚo) ∧
  (∀b,lit (formCode (arithmeticGraphLaw b))<ₚo)

theorem sourceTermDataExists : ∃ d:TermSourceData,d.Valid := by
  obtain ⟨v,hv⟩:=graphProofDataExists varCtorPR
  obtain ⟨z,hz⟩:=graphProofDataExists zeroCtorPR
  obtain ⟨s,hs⟩:=graphProofDataExists succCtorPR
  obtain ⟨b0,hb0⟩:=graphProofDataExists (binaryCtorPR false)
  obtain ⟨b1,hb1⟩:=graphProofDataExists (binaryCtorPR true)
  obtain ⟨vc,hvc⟩:=fixedLawCertificateExists _ varPositionalDerives
  obtain ⟨zc,hzc⟩:=fixedLawCertificateExists _ zeroPositionalDerives
  obtain ⟨sc,hsc⟩:=fixedLawCertificateExists _ succPositionalDerives
  obtain ⟨bc0,hbc0⟩:=fixedLawCertificateExists _ (binaryPositionalDerives false)
  obtain ⟨bc1,hbc1⟩:=fixedLawCertificateExists _ (binaryPositionalDerives true)
  obtain ⟨ac0,hac0⟩:=fixedLawCertificateExists _ (arithmeticGraphLawDerives false)
  obtain ⟨ac1,hac1⟩:=fixedLawCertificateExists _ (arithmeticGraphLawDerives true)
  refine ⟨⟨v,z,s,fun b=>match b with | false=>b0 | true=>b1,vc,zc,sc,fun b=>if b then bc1 else bc0,fun b=>if b then ac1 else ac0⟩,?_⟩
  refine ⟨hv,hz,hs,?_,hvc,hzc,hsc,?_,?_⟩
  · intro b;cases b
    · exact hb0
    · exact hb1
  · intro b;cases b
    · exact hbc0
    · exact hbc1
  · intro b;cases b
    · exact hac0
    · exact hac1

def TermSourceData.limits (d:TermSourceData):List Nat:=
  [formCode (positionalLaw varDirectBody),formCode (positionalLaw zeroDirectBody),formCode (positionalLaw succDirectBody),
   formCode (positionalLaw (binaryTermDirectBody false)),formCode (positionalLaw (binaryTermDirectBody true)),
   formCode (arithmeticGraphLaw false),formCode (arithmeticGraphLaw true)] ++
  d.varGraph.laws ++ d.zeroGraph.laws ++ d.succGraph.laws ++ (d.binaryGraph false).laws ++ (d.binaryGraph true).laws

def TermSourceData.offset (d:TermSourceData):Nat:=d.limits.foldl max 0 + 1

theorem termDataBounded (d:TermSourceData)(o:M)(ho:lit d.offset≤ₚo):d.Bounded o := by
  have one(i:Nat)(hi:i∈d.limits):(lit i:M)<ₚo:=by
    exact leTrans (litLeModel _ _ (Nat.succ_le_succ (foldMaxLe _ _ _ hi))) ho
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi;apply one;unfold TermSourceData.limits;simp [hi]
  · intro i hi;apply one;unfold TermSourceData.limits;simp [hi]
  · intro i hi;apply one;unfold TermSourceData.limits;simp [hi]
  · intro b i hi;apply one;cases b <;> unfold TermSourceData.limits <;> simp [hi]
  · apply one;unfold TermSourceData.limits;simp
  · apply one;unfold TermSourceData.limits;simp
  · apply one;unfold TermSourceData.limits;simp
  · intro b;apply one;cases b <;> unfold TermSourceData.limits <;> simp
  · intro b;apply one;cases b <;> unfold TermSourceData.limits <;> simp
#print axioms sourceTermDataExists
#print axioms termDataBounded
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
