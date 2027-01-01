import ExactReaderPackage
import NativeFiniteReaderCode
import NativeExactRankSelector
import NativeExactMasterRankSelector
import NativeQueryComputability.ExactReaderCode
import NativeQueryComputability.LegacyOracle
import NativeQueryComputability.SourceEventPrune

/-! The actual proof-search index and Stock compiler compose with the
literal native chronological compiler. Every accepted input is sent to
the original historical tCode, with no abstract serializer assumption. -/
namespace NativeQuery.ExactReaderMachine
open Aperture Aperture.Code Aperture.Batch Aperture.Bridge Aperture.ComputabilityBridge Aperture.Graded.PrimitiveDescent.Index
open Aperture.Graded.PrimitiveDescent.Walk (form proof)
open NativeCertificateSearch Z3Source
open NativeQuery.UniformGoalSearch NativeQuery.ExactNameGoalSearch NativeQuery.SerialCutSyntax
open NativeQuery.SourceWalkExact NativeQuery.SourceEventPrune
open NativeQuery.LegacyOracleEvents NativeQuery.SourceLogicalEvents NativeQuery.SourceCheckEvents
open NativeQuery.ExactReaderPackage NativeQuery.NativeChronologicalOracle
open NativeLongAsk.FinitePlan.Numeric.HistoricalCodec
open Nat.Partrec.Code
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable
noncomputable section
theorem fixedAccepted (a : Nat×Nat) : Accepts (fixedK a) (fixedP a) (fixedIndex a) := by
  unfold Accepts
  rw [←fixedIndexExact a]
  exact (GradeRankSelector.selectProof a.1 a.2).checked

theorem masterAccepted (a : Nat) : Accepts (masterK a) (masterP a) (masterIndex a) := by
  unfold Accepts
  rw [←masterIndexExact a]
  exact (LocalMasterSelector.selectProof a).checked

def fixedReaderCode (a : Nat×Nat) := tCode (proofReader (suppliedInput fixedK fixedP fixedIndex fixedAccepted a)).term
def masterReaderCode (a : Nat) := tCode (proofReader (suppliedInput masterK masterP masterIndex masterAccepted a)).term

theorem fixedReaderCodeComputable : Computable fixedReaderCode :=
  readerCodeComputable fixedK fixedP fixedIndex fixedAccepted
    ((Primrec.nat_add.comp Primrec.fst (Primrec.const 2)).to_comp) fixedSyntax fixedIndexComputable

theorem masterReaderCodeComputable : Computable masterReaderCode :=
  readerCodeComputable masterK masterP masterIndex masterAccepted
    ((Primrec.nat_add.comp Aperture.ComputabilityBridge.firstPrim (Primrec.const 2)).to_comp) masterSyntax masterIndexComputable

theorem fixedReaderCodeExact (a : Nat×Nat) :
    fixedReaderCode a=tCode (GradeRankSelector.selectInfinite a.1 a.2).term := by
  apply Option.some.inj
  rw [←fixedPackageExact a]
  unfold fixedPackage
  rw [fixedCutCodeExact]
  exact (compilePackageExact (fixedAccepted a)).symm

theorem masterReaderCodeExact (a : Nat) :
    masterReaderCode a=tCode (LocalMasterSelector.selectInfinite a).term := by
  apply Option.some.inj
  rw [←masterPackageExact a]
  unfold masterPackage
  rw [masterCutCodeExact]
  exact (compilePackageExact (masterAccepted a)).symm

theorem fixedReaderMachineExists : ∃ c : Nat.Partrec.Code, ∀ g a,
    eval c (Nat.pair g a)=Part.some (tCode (GradeRankSelector.selectInfinite g a).term) := by
  have h := fixedReaderCodeComputable.comp Primrec.unpair.to_comp
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp h.partrec)
  exact ⟨c,fun g a=>by rw [hc]; change Part.some (fixedReaderCode (Nat.pair g a).unpair)=_; rw [Nat.unpair_pair,fixedReaderCodeExact]⟩

theorem masterReaderMachineExists : ∃ c : Nat.Partrec.Code, ∀ a,
    eval c a=Part.some (tCode (LocalMasterSelector.selectInfinite a).term) := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp masterReaderCodeComputable.partrec)
  exact ⟨c,fun a=>by rw [hc]; change Part.some (masterReaderCode a)=_; rw [masterReaderCodeExact]⟩

/-! Numerical padding names are represented by finite ignored-query
scripts. Combine these exact PR codes with the actual searched reader
codes to cover every literal name, including finite positions. -/
open NativeQuery.NativeFiniteReader (finiteReaderCodePR finiteReaderCodeExact scriptTerm)
theorem finiteCodePrim : Primrec (unary finiteReaderCodePR) := by
  exact (unaryPrim finiteReaderCodePR).of_eq fun j=>by unfold unary; congr 1; funext i; exact Fin.cases rfl (fun x=>x.elim0) i

theorem goodValuePrim : Primrec (unary LocalMasterSelector.goodCode) := by
  exact (unaryPrim LocalMasterSelector.goodCode).of_eq fun j=>by unfold unary; congr 1; funext i; exact Fin.cases rfl (fun x=>x.elim0) i

theorem badCountPrim : Primrec LocalMasterSelector.badCount := by
  have h : Primrec (fun a : Nat=>(List.range a).foldr
      (fun x s=>if unary LocalMasterSelector.goodCode x=0 then s+1 else s) 0) :=
    Primrec.list_foldr Primrec.list_range (Primrec.const 0)
      (Primrec.to₂ (Primrec.ite (Primrec.eq.comp (goodValuePrim.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 0))
        (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)))
  refine h.of_eq fun a=>?_
  unfold LocalMasterSelector.badCount
  induction List.range a with
  | nil=>rfl
  | cons x xs ih=>
    simp only [List.foldr_cons,List.filter_cons,ih]
    by_cases hx : unary LocalMasterSelector.goodCode x=0 <;> simp [hx]

theorem fixedSelectTermComputable :
    Computable (fun a : Nat×Nat=>tCode (GradeRankSelector.selectTerm a.1 a.2)) := by
  have hc : Computable (fun a : Nat×Nat=>decide ((decode a.2).1=0)) :=
    ((Primrec.eq.comp (firstPrim.comp Primrec.snd) (Primrec.const 0)).decide).to_comp
  have hf : Computable (fun a : Nat×Nat=>unary finiteReaderCodePR (decode a.2).2) :=
    (finiteCodePrim.comp (secondPrim.comp Primrec.snd)).to_comp
  refine (Computable.cond hc hf fixedReaderCodeComputable).of_eq fun a=>?_
  by_cases h : (decode a.2).1=0
  · simp [h,GradeRankSelector.selectTerm,scriptTerm,finiteReaderCodeExact]
  · simp [h,GradeRankSelector.selectTerm,fixedReaderCodeExact]

theorem masterSelectTermComputable :
    Computable (fun a : Nat=>tCode (LocalMasterSelector.selectTerm a)) := by
  have hc : Computable (fun a : Nat=>decide (unary LocalMasterSelector.goodCode a=0)) :=
    ((Primrec.eq.comp goodValuePrim (Primrec.const 0)).decide).to_comp
  have hf : Computable (fun a : Nat=>unary finiteReaderCodePR (LocalMasterSelector.badCount a)) :=
    (finiteCodePrim.comp badCountPrim).to_comp
  refine (Computable.cond hc hf masterReaderCodeComputable).of_eq fun a=>?_
  by_cases h : unary LocalMasterSelector.goodCode a=0
  · have nh : ¬LocalMasterSelector.Good a := by
      intro hg; exact (LocalMasterSelector.goodCodeNonzero _).mpr hg h
    simp [h,nh,LocalMasterSelector.selectTerm,scriptTerm,finiteReaderCodeExact]
  · have hg := (LocalMasterSelector.goodCodeNonzero _).mp h
    simp [h,hg,LocalMasterSelector.selectTerm,masterReaderCodeExact]

theorem fixedSelectTermMachineExists : ∃ c : Nat.Partrec.Code, ∀ g a,
    eval c (Nat.pair g a)=Part.some (tCode (GradeRankSelector.selectTerm g a)) := by
  have h := fixedSelectTermComputable.comp Primrec.unpair.to_comp
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp h.partrec)
  refine ⟨c,fun g a=>?_⟩
  rw [hc]
  change Part.some (tCode (GradeRankSelector.selectTerm (Nat.pair g a).unpair.1 (Nat.pair g a).unpair.2))=_
  rw [Nat.unpair_pair]

theorem masterSelectTermMachineExists : ∃ c : Nat.Partrec.Code, ∀ a,
    eval c a=Part.some (tCode (LocalMasterSelector.selectTerm a)) := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp masterSelectTermComputable.partrec)
  exact ⟨c,fun a=>congrFun hc a⟩

#print axioms finiteCodePrim
#print axioms badCountPrim
#print axioms fixedSelectTermComputable
#print axioms masterSelectTermComputable
#print axioms fixedSelectTermMachineExists
#print axioms masterSelectTermMachineExists
#print axioms eventSourceComputable
#print axioms eventSourceExact
#print axioms readerCodeComputable
#print axioms fixedReaderMachineExists
#print axioms masterReaderMachineExists
end
end NativeQuery.ExactReaderMachine
