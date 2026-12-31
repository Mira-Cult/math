import ParameterFreeReaders.BuchholzIDProofSafetyDerive
namespace ParameterFreeReaders.Buchholz.ID
open ND
derive_safety StandardProof.disjunction
attribute [simp] StandardProof.disjunction_safe
derive_safety mergeDisj
attribute [simp] mergeDisj_safe
derive_safety implicationApply
attribute [simp] implicationApply_safe
derive_safety universalApply
attribute [simp] universalApply_safe
derive_safety Candidates.ND.weaken
derive_safety Candidates.ND.impIntro
derive_safety Candidates.ND.impElim
derive_safety Candidates.ND.andIntro
derive_safety Candidates.ND.andLeft
derive_safety Candidates.ND.andRight
derive_safety Candidates.ND.allIntro
derive_safety Candidates.ND.allElim
derive_safety Candidates.ND.existsIntro
derive_safety Candidates.ND.existsElim
derive_safety Candidates.ND.orLeft
derive_safety Candidates.ND.orRight
derive_safety Candidates.ND.orElim
derive_safety Candidates.ND.contradiction
derive_safety Candidates.ND.negIntro
derive_safety Candidates.ND.theoremIn
end ParameterFreeReaders.Buchholz.ID
