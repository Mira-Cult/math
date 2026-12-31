import ParameterFreeReadersCoding.ProofSafetyRecTransitions
import ParameterFreeReadersCoding.ProofSafetyGround
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 512
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.KB
variable {B : Bank}
attribute [local simp] instRename compRename PRSource.graphRename retOK_rename evalRenameSafety loopAllRename loopOKRename loopTemplateAt loopTemplateSucc
@[local simp] theorem renameSuccSafety (n : NTerm) (r : Nat→Nat) : n.succ.rename r=(n.rename r).succ := by cases n <;> rfl
@[local simp] theorem renameVarLoopSafety (r : Nat→Nat) (n : Nat) : (NTerm.var n).rename r=.var (r n) := rfl
derive_safety recNextGoodCore
attribute [simp] recNextGoodCore_safe
derive_safety recNextGood
attribute [simp] recNextGood_safe

theorem recAtGoodCore_safe (history : PR 2) (p : PR 3) (i : Nat) (A : Formula)
    (j n z f k a : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (allow : Nat→Bool) :
    (recAtGoodCore history p i A j n z f k a ρ hB hi).leastAllowed allow=true := by
  unfold recAtGoodCore
  apply goodIntro_safe
  simp only [id]
  strip_proof_cast
  · simp [instRename,loopAllRename,PRSource.graphRename,NTerm.rename] <;> repeat' constructor
  · apply withGraph_safe
    try simp only [id]
    strip_proof_cast
    · simp [instRename,loopAllRename,PRSource.graphRename,PRSource.graphBody,retOK_rename,NTerm.rename] <;> repeat' constructor
    · apply useBack_safe
      · apply recAtBack_safe
      · apply arrowElim_safe
        · apply ND.hyp_safe
        · apply ND.hyp_safe
        · apply recNextGood_safe <;> apply ND.hyp_safe
      · intro g hg
        -- The source uses the roster membership directly to select a hypothesis.
        apply ND.hyp_safe
attribute [simp] recAtGoodCore_safe
derive_safety recAtGood
attribute [simp] recAtGood_safe
derive_safety numeralGraphCandidate
attribute [simp] numeralGraphCandidate_safe
derive_safety loopPointZero
attribute [simp] loopPointZero_safe

theorem loopPointSucc_safe (history : PR 2) (p : PR 3) (i : Nat) (A : Formula)
    (j n z f k : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (allow : Nat→Bool) :
    (loopPointSucc history p i A j n z f k ρ hB hi).leastAllowed allow=true := by
  unfold loopPointSucc
  apply withGraph_safe
  simp only [id]
  all_goals repeat' first | assumption | strip_proof_cast | apply_proof_safety | simp only [StandardProof.leastAllowed, id, Bool.and_eq_true] | (intro) | singleton_roster_eq | subst_proof_index | apply And.intro | split | simp [*]
  all_goals first | rfl | simp [PRSource.graphBody,shiftAssignment]
attribute [simp] loopPointSucc_safe
derive_safety loopBase
attribute [simp] loopBase_safe
derive_safety loopStep
attribute [simp] loopStep_safe
derive_safety loopAllProof
attribute [simp] loopAllProof_safe
#print axioms loopAllProof_safe
end ParameterFreeReaders.Buchholz.ID.Candidates
