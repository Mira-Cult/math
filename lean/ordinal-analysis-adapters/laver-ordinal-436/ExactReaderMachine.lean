import ExactReaderPackage
import NativeFiniteReaderCode
import NativeExactRankSelector
import NativeExactMasterRankSelector
import NativeQueryComputability.SourceClosedExact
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
def normalizedProof (j : Nat) := unary DescentReview.Q.normProof j

theorem normalizedProofPrim : Primrec normalizedProof := by
  exact (unaryPrim DescentReview.Q.normProof).of_eq fun j=>by unfold normalizedProof unary; congr 1; funext i; exact Fin.cases rfl (fun x=>x.elim0) i

theorem normalizedProofExact (j : Nat) : normalizedProof j=proof (decodedProof j) :=
  DescentReview.Q.normProof_ok j (j+1) (Nat.lt_succ_self _)

variable {A : Type} [Primcodable A]
variable (k : A→Nat) (p : A→PR 2) (j : A→Nat)
variable (accepted : ∀ a, Accepts (k a) (p a) (j a))

def suppliedInput (a : A) : Aperture.Tier.Source.Target.Input (k a) :=
  ⟨p a,decodedProof (j a),accepted a⟩

def eventSource (a : A) : Events :=
  closedEvents (k a) (normalizedProof (j a)) (NativeQuery.GoalEnvelope.woCode (formulaOutput (p a)))

attribute [local irreducible] closedEvents normalizedProof formulaOutput NativeQuery.GoalEnvelope.woCode
set_option maxHeartbeats 500000 in
theorem eventSourceComputable (hk : Computable k) (hp : SyntaxPR p) (hj : Computable j) :
    Computable (eventSource k p j) := by
  have hn : Computable (fun a : A => normalizedProof (j a)) :=
    normalizedProofPrim.to_comp.comp hj
  have hf : Computable (fun a : A => formulaOutput (p a)) := formulaFamilyComputable p hp
  have hw : Computable (fun a : A => NativeQuery.GoalEnvelope.woCode (formulaOutput (p a))) :=
    NativeQuery.GoalEnvelope.woCodePR.to_comp.comp hf
  have hargs : Computable (fun a : A => (k a, normalizedProof (j a), NativeQuery.GoalEnvelope.woCode (formulaOutput (p a)))) :=
    hk.pair (hn.pair hw)
  exact closedEventsComputable.comp hargs

attribute [local semireducible] closedEvents normalizedProof formulaOutput NativeQuery.GoalEnvelope.woCode

omit [Primcodable A] in
theorem eventSourceExact (a : A) : eventSource k p j a=events (Aperture.Tier.Source.Target.proofTerm (suppliedInput k p j accepted a)).typed := by
  unfold eventSource suppliedInput formulaOutput
  erw [normalizedProofExact,NativeQuery.GoalEnvelope.woCodeExact]
  erw [closedExact _ _ _ (accepted a)]
  rfl

theorem readerCodeComputable (hk : Computable k) (hp : SyntaxPR p) (hj : Computable j) :
    Computable (fun a=>tCode (proofReader (suppliedInput k p j accepted a)).term) := by
  obtain ⟨c,hc⟩ := fromClosedEventsMachine
  have e : Computable (fun a=>Encodable.encode (serial (p a), k a-2,eventSource k p j a)) :=
    Computable.encode.comp (hp.to_comp.pair ((Primrec.nat_sub.to_comp.comp hk (Computable.const 2)).pair
      (eventSourceComputable k p j hk hp hj)))
  have he : Partrec (fun a=>eval c (Encodable.encode (serial (p a), k a-2,eventSource k p j a))) :=
    eval_part.comp (Computable.const c) e
  apply he.of_eq_tot
  intro a
  rw [eventSourceExact k p j accepted a]
  erw [hc (suppliedInput k p j accepted a)]
  exact Part.mem_some _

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
