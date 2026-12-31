import ActualCutSyntax
import UniformGoalSearch

/-! Uniform recursive least certificate search from the literal
fixed-grade and same-grade master names, not supplied sequent codes. -/
namespace NativeQuery.ExactNameGoalSearch
open Aperture Aperture.Bridge Aperture.Batch Aperture.ComputabilityBridge
open NativeQuery.UniformGoalSearch NativeQuery.SerialCutSyntax
open NativeCertificateSearch
open FiniteOrderAnalysis.MasterGradePositions
open Z3Source
noncomputable section

def fixedK (a : Nat × Nat) := a.1+2
def fixedP (a : Nat × Nat) := GradeRankSelector.nameCutCode a.1 a.2
theorem fixedCert (a : Nat × Nat) : ∃ f : Pf, infer (Ctx.empty (fixedK a)) f=some ⟨[],[WO (Formula.formula (fixedP a))]⟩ := GradeRankSelector.nameCutStock a.1 a.2

theorem fixedSyntax : SyntaxPR fixedP :=
  (show Primrec (fun a : Nat × Nat=>fixedCutCode a.1 a.2) from fixedCutCodePR).of_eq fun a=>fixedCutCodeExact a.1 a.2

def fixedIndex := proofIndex fixedK fixedP fixedCert
theorem fixedIndexComputable : Computable fixedIndex :=
  proofIndexComputable fixedK fixedP fixedCert
    ((Primrec.nat_add.comp Primrec.fst (Primrec.const 2)).to_comp) fixedSyntax

theorem fixedIndexExact (a : Nat × Nat) :
    (GradeRankSelector.selectProof a.1 a.2).proof=decodedProof (fixedIndex a) :=
  proofIndexExact fixedK fixedP fixedCert a

def masterK (a : Nat) := gradeOf a+2
def masterP := LocalMasterSelector.cutCode
theorem masterCert (a : Nat) : ∃ f : Pf, infer (Ctx.empty (masterK a)) f=some ⟨[],[WO (Formula.formula (masterP a))]⟩ := LocalMasterSelector.cutStock a
theorem masterSyntax : SyntaxPR masterP :=
  masterCutCodePR.of_eq masterCutCodeExact

def masterIndex := proofIndex masterK masterP masterCert
theorem masterIndexComputable : Computable masterIndex :=
  proofIndexComputable masterK masterP masterCert
    ((Primrec.nat_add.comp firstPrim (Primrec.const 2)).to_comp) masterSyntax
theorem masterIndexExact (a : Nat) :
    (LocalMasterSelector.selectProof a).proof=decodedProof (masterIndex a) :=
  proofIndexExact masterK masterP masterCert a

theorem fixedMachineExists : ∃ c : Nat.Partrec.Code, ∀ g a,
    Nat.Partrec.Code.eval c (Nat.pair g a)=Part.some (fixedIndex (g,a)) := by
  have h : Computable (fun x : Nat=>fixedIndex x.unpair) :=
    fixedIndexComputable.comp Primrec.unpair.to_comp
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp h.partrec)
  exact ⟨c,fun g a=>by rw [hc]; simp [Nat.unpair_pair]⟩

theorem masterMachineExists : ∃ c : Nat.Partrec.Code, ∀ a,
    Nat.Partrec.Code.eval c a=Part.some (masterIndex a) := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp masterIndexComputable.partrec)
  exact ⟨c,fun a=>congrFun hc a⟩

#print axioms fixedIndexComputable
#print axioms fixedIndexExact
#print axioms masterIndexComputable
#print axioms masterIndexExact
#print axioms fixedMachineExists
#print axioms masterMachineExists
end
end NativeQuery.ExactNameGoalSearch
