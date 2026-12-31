import ParameterFreeReadersCoding.ProofSafetyApplication
import ParameterFreeReadersCoding.ProofSafetyGround
import ParameterFreeReadersCoding.PrimitiveCandidateRule
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 512
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.KB
variable {B : Bank}
attribute [local simp] instRename compRename PRSource.graphRename retOK_rename evalRenameSafety numeralPredAt
derive_safety primEvalBack
attribute [simp] primEvalBack_safe
derive_safety primLeftBack
attribute [simp] primLeftBack_safe
derive_safety primRightBack
attribute [simp] primRightBack_safe
derive_safety primValueShape
attribute [simp] primValueShape_safe

theorem primRightGoodCore_safe (history : PR 2) (p : PR 3) (i c : Nat) (v k b : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (allow : Nat→Bool) :
    (primRightGoodCore history p i c v k b ρ hB hi).leastAllowed allow=true := by
  unfold primRightGoodCore
  apply goodIntro_safe
  simp only [id]
  strip_proof_cast
  · simp [instRename,PRSource.graphRename,NTerm.rename] <;> repeat' constructor
  · apply withGraph_safe
    try simp only [id]
    strip_proof_cast
    · simp [instRename,PRSource.graphRename,PRSource.graphBody,retOK_rename,NTerm.rename] <;> repeat' constructor
    · apply useBack_safe
      · apply primRightBack_safe
      · apply goodElim_safe
        · apply ND.hyp_safe
        · strip_proof_cast
          · simp [numeralPredAt]
          · apply useSequent_safe
            · apply primValueShape_safe
            · intro a ha; singleton_roster_eq; apply ND.hyp_safe
      · intro a ha
        split
        · subst a; apply ND.hyp_safe
        · singleton_roster_eq; apply ND.hyp_safe
attribute [simp] primRightGoodCore_safe
derive_safety primRightGood
attribute [simp] primRightGood_safe

theorem primLeftGoodCore_safe (history : PR 2) (p : PR 3) (i c u : Nat) (e k q : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (allow : Nat→Bool) :
    (primLeftGoodCore history p i c u e k q ρ hB hi).leastAllowed allow=true := by
  unfold primLeftGoodCore
  apply goodIntro_safe
  simp only [id]
  strip_proof_cast
  · simp [instRename,compRename,PRSource.graphRename,NTerm.rename] <;> repeat' constructor
  · apply withGraph_safe
    try simp only [id]
    strip_proof_cast
    · simp [instRename,compRename,PRSource.graphRename,PRSource.graphBody,retOK_rename,NTerm.rename] <;> repeat' constructor
    · apply useBack_safe
      · apply primLeftBack_safe
      · apply compElim_safe
        · apply ND.hyp_safe
        · apply primRightGood_safe <;> apply ND.hyp_safe
      · intro a ha
        split
        · subst a; apply ND.hyp_safe
        · singleton_roster_eq; apply ND.hyp_safe
attribute [simp] primLeftGoodCore_safe
derive_safety primLeftGood
attribute [simp] primLeftGood_safe
theorem primFundamentalCore_safe (history : PR 2) (p : PR 3) (i c t u : Nat) (e : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (allow : Nat→Bool) :
    (primFundamentalCore history p i c t u e ρ hB hi).leastAllowed allow=true := by
  unfold primFundamentalCore
  apply compIntro_safe
  simp only [id]
  strip_proof_cast
  · simp [compRename,NTerm.rename] <;> repeat' constructor
  · apply withGraph_safe
    try simp only [id]
    strip_proof_cast
    · simp [instRename,compRename,PRSource.graphBody,NTerm.rename] <;> repeat' constructor
    · apply useBack_safe
      · apply primEvalBack_safe
      · apply compElim_safe
        · apply ND.hyp_safe
        · apply primLeftGood_safe <;> apply ND.hyp_safe
      · intro a ha
        singleton_roster_eq
        apply ND.hyp_safe
attribute [simp] primFundamentalCore_safe
#print axioms primFundamentalCore_safe
end ParameterFreeReaders.Buchholz.ID.Candidates
