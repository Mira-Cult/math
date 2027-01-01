import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyRecLoop
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 2048
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
attribute [local simp] instRename compRename PRSource.graphRename retOK_rename PRSource.graphBody
attribute [local simp] NTerm.rename_comp Nat.succ_eq_add_one loopAllRename loopOKRename loopTemplateAt loopTemplateSucc
attribute [local simp] loopBodyJ loopBodyZ loopBodyF loopBodyK
attribute [local simp] renameSuccRecReady renameVarRecReady evalRenameRecReady
theorem Closure.recSGoodCore_ready {B : Bank}
    (history : PR 2) (p : PR 3) (i : Nat) (A : Formula) (n z k b : NTerm) (ρ : Nat→NTerm)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length)
    (hc : ClosureReady history p i hB) :
    PRAReady history p (Closure.recSGoodCore history p i A n z k b ρ hB hi) := by
  unfold Closure.recSGoodCore
  apply goodIntro_ready
  simp only [id]
  strip_ready_cast
  · simp [instRename,PRSource.graphRename] <;> constructor <;> rfl
  · apply useBack_ready
    · exact PRAReady.recSBack _ _ _ _ _ _ _ _ _ _ hc
    · apply loopElim_ready
      · apply ND.theoremIn_ready
        apply Closure.loopAllProof_ready
        exact hc
      · apply ND.hyp_ready
      · apply ND.hyp_ready
      · apply ND.hyp_ready
    · intro g hg
      singleton_roster_eq
      apply ND.hyp_ready

#print axioms Closure.recSGoodCore_ready
end ParameterFreeReaders.Buchholz.ID.Candidates
