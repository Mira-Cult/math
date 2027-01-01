import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyRecFrames
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 2048
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
attribute [local simp] instRename compRename PRSource.graphRename retOK_rename PRSource.graphBody
attribute [local simp] NTerm.rename_comp Nat.succ_eq_add_one loopAllRename loopOKRename loopTemplateAt loopTemplateSucc
attribute [local simp] loopBodyJ loopBodyZ loopBodyF loopBodyK
attribute [local simp] renameSuccRecReady renameVarRecReady evalRenameRecReady
derive_ready Closure.loopPointSucc
#print axioms Closure.loopPointSucc_ready
derive_ready Closure.loopBase
#print axioms Closure.loopBase_ready
derive_ready Closure.loopStep
#print axioms Closure.loopStep_ready
derive_ready Closure.loopAllProof
#print axioms Closure.loopAllProof_ready
end ParameterFreeReaders.Buchholz.ID.Candidates
