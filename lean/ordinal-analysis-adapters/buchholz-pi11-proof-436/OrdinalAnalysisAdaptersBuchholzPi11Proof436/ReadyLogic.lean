import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyDerive
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID
open ND
derive_ready StandardProof.disjunction
derive_ready mergeDisj
derive_ready implicationApply
derive_ready universalApply
derive_ready Candidates.ND.weaken
derive_ready Candidates.ND.hyp
derive_ready Candidates.ND.impIntro
derive_ready Candidates.ND.impElim
derive_ready Candidates.ND.andIntro
derive_ready Candidates.ND.andLeft
derive_ready Candidates.ND.andRight
derive_ready Candidates.ND.allIntro
derive_ready Candidates.ND.allElim
derive_ready Candidates.ND.existsIntro
derive_ready Candidates.ND.existsElim
derive_ready Candidates.ND.orLeft
derive_ready Candidates.ND.orRight
derive_ready Candidates.ND.orElim
derive_ready Candidates.ND.contradiction
derive_ready Candidates.ND.negIntro
derive_ready Candidates.ND.theoremIn
#print axioms Candidates.ND.existsElim_ready
end ParameterFreeReaders.Buchholz.ID
