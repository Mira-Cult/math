import ParameterFreeReadersCoding.ProofSafetyApplication
import ParameterFreeReadersCoding.RecCandidateRule
set_option maxHeartbeats 200000
set_option maxRecDepth 512
namespace ParameterFreeReaders.Buchholz.ID.Candidates
attribute [local simp] instRename compRename PRSource.graphRename retOK_rename evalRenameSafety
attribute [local simp] loopBodyJ loopBodyZ loopBodyF loopBodyK
derive_safety recEvalBack
attribute [simp] recEvalBack_safe
derive_safety recNBack
attribute [simp] recNBack_safe
derive_safety recZBack
attribute [simp] recZBack_safe
derive_safety recSBack
attribute [simp] recSBack_safe
derive_safety loopZeroBack
attribute [simp] loopZeroBack_safe
derive_safety loopSuccBack
attribute [simp] loopSuccBack_safe
derive_safety recAtBack
attribute [simp] recAtBack_safe
derive_safety recNextBack
attribute [simp] recNextBack_safe
derive_safety loopElim
attribute [simp] loopElim_safe
derive_safety loopIntro
attribute [simp] loopIntro_safe
end ParameterFreeReaders.Buchholz.ID.Candidates
