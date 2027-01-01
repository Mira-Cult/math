import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyRecPrefix
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 2048
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
attribute [local simp] instRename compRename PRSource.graphRename retOK_rename PRSource.graphBody
attribute [local simp] NTerm.rename_comp Nat.succ_eq_add_one loopAllRename loopOKRename loopTemplateAt loopTemplateSucc
attribute [local simp] loopBodyJ loopBodyZ loopBodyF loopBodyK
attribute [local simp] renameSuccRecReady renameVarRecReady evalRenameRecReady
derive_ready Closure.recNextGoodCore
#print axioms Closure.recNextGoodCore_ready
derive_ready Closure.recNextGood
#print axioms Closure.recNextGood_ready
derive_ready Closure.recAtGoodCore
#print axioms Closure.recAtGoodCore_ready
derive_ready Closure.recAtGood
#print axioms Closure.recAtGood_ready
derive_ready Closure.loopPointZero
#print axioms Closure.loopPointZero_ready
end ParameterFreeReaders.Buchholz.ID.Candidates
