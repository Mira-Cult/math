import ParameterFreeReadersCoding.ProofSafetyComposition
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option maxRecDepth 512
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
attribute [local simp] instRename compRename PRSource.graphRename retOK_rename evalRenameSafety
variable {B : Bank}
derive_safety fnFrameGoodCore
attribute [simp] fnFrameGoodCore_safe
derive_safety fnFrameGood
attribute [simp] fnFrameGood_safe

theorem argFrameGoodCore_safe (history : PR 2) (p : PR 3) (i x : Nat) (A C : Formula) (e k q : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (allow : Nat→Bool) :
    (argFrameGoodCore history p i x A C e k q ρ hB hi).leastAllowed allow=true := by
  unfold argFrameGoodCore
  apply goodIntro_safe
  simp only [id]
  strip_proof_cast
  · simp [instRename,compRename,PRSource.graphRename,NTerm.rename] <;> repeat' constructor
  · apply withGraph_safe
    try simp only [id]
    strip_proof_cast
    · simp [instRename,compRename,PRSource.graphRename,retOK_rename,PRSource.graphBody,NTerm.rename] <;> repeat' constructor
    · apply useBack_safe
      · apply appArgBack_safe
      · apply compElim_safe
        · apply ND.hyp_safe
        · apply fnFrameGood_safe <;> apply ND.hyp_safe
      · intro a ha
        split
        · subst a
          apply ND.hyp_safe
        · singleton_roster_eq
          apply ND.hyp_safe
attribute [simp] argFrameGoodCore_safe
derive_safety argFrameGood
attribute [simp] argFrameGood_safe
derive_safety appFundamentalCore
attribute [simp] appFundamentalCore_safe
#print axioms appFundamentalCore_safe
end ParameterFreeReaders.Buchholz.ID.Candidates
