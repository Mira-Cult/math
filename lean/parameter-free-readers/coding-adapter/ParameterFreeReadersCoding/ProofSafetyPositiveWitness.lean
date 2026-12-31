import ParameterFreeReadersCoding.ProofSafetyApplication
import ParameterFreeReadersCoding.ProofSafetyGround
import ParameterFreeReadersCoding.AppWitnessRule
import ParameterFreeReadersCoding.WitnessFamilyElim
set_option autoImplicit false
set_option warning.simp.otherHead false
set_option maxRecDepth 512
set_option maxHeartbeats 300000
namespace ParameterFreeReaders.Buchholz.ID.Candidates
@[local simp] theorem shiftExtendExpandedSafety (U : Formula) (ρ : Nat→Formula) :
    (fun i=>shiftPred (extendAssignment U ρ i))=extendAssignment (shiftPred U) (fun i=>shiftPred (ρ i)) := shiftExtend U ρ
attribute [local simp] Formula.rename renameVarSafety renameNumSafety
open ParameterFreeReaders
attribute [local simp] graphOK_shift graphBadBodyAt structuredGoodAt structuredPoly polyBodyAt structuredArr arrBodyAAt arrBodyKAt readSingleton memberBodyAt familyBodyAt sliceBodyAt familyMemberRename familyInRename sliceInRename instFamily readSliceFamily instRename compRename PRSource.graphRename retOK_rename evalRenameSafety structuredGoodRename specializationGood localReadGood compShiftPred singletonShift localReadShift inst2_rename shiftLocal shiftExtend specWitness PRSource.graphBody
derive_safety graphTransportGuarded
attribute [simp] graphTransportGuarded_safe
derive_safety genEvalBack
attribute [simp] genEvalBack_safe
derive_safety specEvalBack
attribute [simp] specEvalBack_safe
derive_safety openReturnBack
attribute [simp] openReturnBack_safe
derive_safety polyOpenTransport
attribute [simp] polyOpenTransport_safe
derive_safety polyShapeClause
attribute [simp] polyShapeClause_safe
theorem structuredGoodElim_safe {B : Bank} {truth : Nat→List Nat→Bool}
    (s : RuntimeSymbols) (a : NamedTy) (ha : a.general) (names ρ : Nat→Formula)
    (v k : NTerm) (W : WitnessData) (Γ : Sequent)
    (g : _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND.Derives B truth Γ (structuredGood s a names ρ k W))
    (allow : Nat→Bool) (hg : g.leastAllowed allow=true) :
    (structuredGoodElim s a ha names ρ v k W Γ g).leastAllowed allow=true := by
  unfold structuredGoodElim
  simp only
  strip_proof_cast
  · rw [structuredGoodAt _ _ ha]
  · apply ND.allElim_safe
    exact hg
attribute [simp] structuredGoodElim_safe
derive_safety structuredGoodIntro
attribute [simp] structuredGoodIntro_safe
derive_safety polyWitnessIntro
attribute [simp] polyWitnessIntro_safe
derive_safety arrWitnessIntro
attribute [simp] arrWitnessIntro_safe
derive_safety singletonWitness
attribute [simp] singletonWitness_safe
derive_safety em
attribute [simp] em_safe
derive_safety familyIntro
attribute [simp] familyIntro_safe
derive_safety sliceIntro
attribute [simp] sliceIntro_safe
derive_safety pairFamilyTransportInst
attribute [simp] pairFamilyTransportInst_safe
derive_safety sliceElim
attribute [simp] sliceElim_safe
derive_safety openingGoodCore
attribute [simp] openingGoodCore_safe
end ParameterFreeReaders.Buchholz.ID.Candidates
