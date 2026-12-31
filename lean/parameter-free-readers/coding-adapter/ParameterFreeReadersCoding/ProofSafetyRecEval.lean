import ParameterFreeReadersCoding.ProofSafetyRecRoster
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 512
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.KB
variable {B : Bank}
attribute [local simp] instRename compRename PRSource.graphRename retOK_rename evalRenameSafety loopAllRename loopOKRename
derive_safety recSGoodCore
attribute [simp] recSGoodCore_safe

theorem recZGoodCore_safe (history : PR 2) (p : PR 3) (i st : Nat) (A : Formula)
    (n e k r : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (allow : Nat→Bool) :
    (recZGoodCore history p i st A n e k r ρ hB hi).leastAllowed allow=true := by
  unfold recZGoodCore
  apply goodIntro_safe
  simp only [id]
  strip_proof_cast
  · simp [instRename,compRename,PRSource.graphRename,NTerm.rename] <;> repeat' constructor
  · apply withGraph_safe
    try simp only [id]
    strip_proof_cast
    · simp [instRename,compRename,PRSource.graphRename,PRSource.graphBody,retOK_rename,NTerm.rename] <;> repeat' constructor
    · apply useBack_safe
      · apply recZBack_safe
      · apply compElim_safe
        · apply ND.hyp_safe
        · apply useRoster_safe
          · apply recSGoodCore_safe
          · simp only [DerivationRoster.leastAllowed,Bool.and_eq_true,Bool.and_true]
            repeat' first | apply And.intro | apply ND.hyp_safe
      · intro q hq; apply ND.hyp_safe
attribute [simp] recZGoodCore_safe
derive_safety numeralPayloadGraph
attribute [simp] numeralPayloadGraph_safe

theorem recNGoodCore_safe (history : PR 2) (p : PR 3) (i zz st : Nat) (A : Formula)
    (e k q : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (allow : Nat→Bool) :
    (recNGoodCore history p i zz st A e k q ρ hB hi).leastAllowed allow=true := by
  unfold recNGoodCore
  apply goodIntro_safe
  simp only [id]
  strip_proof_cast
  · simp [instRename,compRename,PRSource.graphRename,NTerm.rename] <;> repeat' constructor
  · apply withGraph_safe
    try simp only [id]
    strip_proof_cast
    · simp [instRename,compRename,PRSource.graphRename,PRSource.graphBody,retOK_rename,NTerm.rename] <;> repeat' constructor
    · apply withGraph_safe
      try simp only [id]
      strip_proof_cast
      · simp [instRename,compRename,PRSource.graphRename,PRSource.graphBody,retOK_rename,NTerm.rename] <;> repeat' constructor
      · apply useBack_safe
        · apply recNBack_safe
        · apply compElim_safe
          · apply ND.hyp_safe
          · apply useRoster_safe
            · apply recZGoodCore_safe
            · simp only [DerivationRoster.leastAllowed,Bool.and_eq_true,Bool.and_true]
              repeat' first | apply And.intro | apply ND.hyp_safe
        · intro a ha
          split
          · subst a
            apply ND.weaken_safe
            apply numeralPayloadGraph_safe
          · apply ND.hyp_safe
attribute [simp] recNGoodCore_safe

theorem recFundamentalCore_safe (history : PR 2) (p : PR 3) (i n z st : Nat) (A : Formula)
    (e : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (allow : Nat→Bool) :
    (recFundamentalCore history p i n z st A e ρ hB hi).leastAllowed allow=true := by
  unfold recFundamentalCore
  apply compIntro_safe
  simp only [id]
  strip_proof_cast
  · simp [compRename,NTerm.rename] <;> repeat' constructor
  · apply withGraph_safe
    try simp only [id]
    strip_proof_cast
    · simp [instRename,compRename,PRSource.graphBody,evalRenameSafety,NTerm.rename] <;> repeat' constructor
    · apply useBack_safe
      · apply recEvalBack_safe
      · apply compElim_safe
        · apply ND.hyp_safe
        · apply useRoster_safe
          · apply recNGoodCore_safe
          · simp only [DerivationRoster.leastAllowed,Bool.and_eq_true,Bool.and_true]
            repeat' first | apply And.intro | apply ND.hyp_safe
      · intro a ha; singleton_roster_eq; apply ND.hyp_safe
attribute [simp] recFundamentalCore_safe
#print axioms recFundamentalCore_safe
end ParameterFreeReaders.Buchholz.ID.Candidates
