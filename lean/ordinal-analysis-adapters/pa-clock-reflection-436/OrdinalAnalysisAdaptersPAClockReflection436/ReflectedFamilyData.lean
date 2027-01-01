import OrdinalAnalysisAdaptersPAClockReflection436.FamilyLawParity
import OrdinalAnalysisAdaptersPAClockReflection436.FormulaCourseWrapper
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option maxRecDepth 12000
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open L2Logic.DirectGraph
open PALogic.Spec.PA.NumericSyntax (formValidPR)
open PALogic.Spec.PA.Certificate.NumericalCheck
variable {M:Type} [Ops M] [Aperture.PRA.Model M]

structure FamilySourceData where
  formulaData:FormulaSourceData
  pack:PackSourceData
  secondData:GraphProofData second
  validData:GraphProofData formValidPR
  law:Nat

def FamilySourceData.Valid (d:FamilySourceData):Prop:=
  d.formulaData.Valid ∧ d.pack.Valid ∧ d.secondData.Valid ∧ d.validData.Valid ∧
    test checkedPR d.law (encodeFormula (positionalLaw familyDirectBody))=1

def FamilySourceData.Bounded (d:FamilySourceData)(o:M):Prop:=
  d.formulaData.Bounded o ∧ d.pack.Bounded o ∧ d.secondData.Bounded o ∧ d.validData.Bounded o ∧
    lit (formCode (positionalLaw familyDirectBody))<ₚo

theorem familySourceDataExists:∃d:FamilySourceData,d.Valid:=by
  classical
  obtain ⟨fd,hfd⟩:=formulaSourceDataExists
  obtain ⟨p0,hp0⟩:=fixedLawCertificateExists _ (packSideDerives false)
  obtain ⟨p1,hp1⟩:=fixedLawCertificateExists _ (packSideDerives true)
  obtain ⟨pt,hpt⟩:=fixedLawCertificateExists _ packTotalDerives
  obtain ⟨s,hs⟩:=graphProofDataExists second
  obtain ⟨v,hv⟩:=graphProofDataExists formValidPR
  have familyPos:PALogic.Spec.PA.Derives (positionalLaw familyDirectBody):=
    positionalFromClosed _ (fun _ _ _ B _=>familyDirectValid B)
  obtain ⟨c,hc⟩:=fixedLawCertificateExists _ familyPos
  refine ⟨⟨fd,⟨fun b=>if b then p1 else p0,pt⟩,s,v,c⟩,hfd,⟨?_,hpt⟩,hs,hv,hc⟩
  intro b;cases b
  · exact hp0
  · exact hp1

def FamilySourceData.limits (d:FamilySourceData):List Nat:=
  [formCode (positionalLaw (packSideBody false)),formCode (positionalLaw (packSideBody true)),
   formCode (positionalLaw packTotalBody),formCode (positionalLaw familyDirectBody),formCode templatePA]++
  d.formulaData.limits++d.secondData.laws++d.validData.laws

def FamilySourceData.offset (d:FamilySourceData):Nat:=d.limits.foldl max 0 + 1

theorem familyDataBounded (d:FamilySourceData)(o:M)(ho:lit d.offset≤ₚo):d.Bounded o:=by
  have only(i:Nat)(hi:i∈d.limits):(lit i:M)<ₚo:=
    leTrans (litLeModel _ _ (Nat.succ_le_succ (foldMaxLe _ _ _ hi))) ho
  have fd:d.formulaData.Bounded o:=by
    apply formulaDataBounded
    have le:lit d.formulaData.offset≤ₚ(lit d.offset:M):=by
      apply litLeModel
      unfold FormulaSourceData.offset FamilySourceData.offset
      have h:∀i∈d.formulaData.limits,i≤d.limits.foldl max 0:=by intro i hi;apply foldMaxLe;unfold FamilySourceData.limits;simp [hi]
      have aux:∀ (xs:List Nat) (m:Nat),m≤d.limits.foldl max 0→(∀i∈xs,i≤d.limits.foldl max 0)→xs.foldl max m≤d.limits.foldl max 0:=by
        intro xs;induction xs with
        | nil=>intro m hm _;exact hm
        | cons t ts ih=>intro m hm hl;apply ih;exact max_le hm (hl t (by simp));intro i hi;exact hl i (by simp [hi])
      exact Nat.succ_le_succ (aux _ _ (Nat.zero_le _) h)
    exact leTrans le ho
  refine ⟨fd,⟨?_,?_⟩,?_,?_,?_⟩
  · intro b;cases b <;> apply only <;> unfold FamilySourceData.limits <;> simp
  · apply only;unfold FamilySourceData.limits;simp
  · intro i hi;apply only;unfold FamilySourceData.limits;simp [hi]
  · intro i hi;apply only;unfold FamilySourceData.limits;simp [hi]
  · apply only;unfold FamilySourceData.limits;simp

theorem familyLimitBound (d:FamilySourceData)(o:M)(ho:lit d.offset≤ₚo)(i:Nat)(hi:i∈d.limits):lit i<ₚo:=
    leTrans (litLeModel _ _ (Nat.succ_le_succ (foldMaxLe _ _ _ hi))) ho

theorem familyTargetMember (d:FamilySourceData):formCode templatePA∈d.limits:=by
  unfold FamilySourceData.limits
  simp only [List.mem_append,List.mem_cons]
  exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
#print axioms familySourceDataExists
#print axioms familyDataBounded
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
