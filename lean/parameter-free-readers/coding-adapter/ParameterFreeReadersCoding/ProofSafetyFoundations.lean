import ParameterFreeReaders.BuchholzIDProofSafetyLogic
import ParameterFreeReaders.BuchholzIDCandidateRules
import ParameterFreeReadersCoding.PRGraphEquations
set_option maxHeartbeats 1000000
namespace ParameterFreeReaders.Buchholz.ID
open PRSource
attribute [local simp] graphAt Formula.inductionFailure Formula.neg
attribute [local simp] recTemplateAt recTemplateSucc
derive_safety introGraph
attribute [simp] introGraph_safe
derive_safety bindGraph
attribute [simp] bindGraph_safe
derive_safety bindGraphClosed
attribute [simp] bindGraphClosed_safe
derive_safety graphAxiom
attribute [simp] graphAxiom_safe
derive_safety zeroTotal
attribute [simp] zeroTotal_safe
derive_safety succTotal
attribute [simp] succTotal_safe
derive_safety projTotal
attribute [simp] projTotal_safe
derive_safety compositionClause
attribute [simp] compositionClause_safe
derive_safety recZeroClause
attribute [simp] recZeroClause_safe
derive_safety recSuccClause
attribute [simp] recSuccClause_safe
derive_safety inductionTotal
attribute [simp] inductionTotal_safe
derive_safety recBaseTotal
attribute [simp] recBaseTotal_safe
derive_safety recStepTotal
attribute [simp] recStepTotal_safe
theorem PRSource.recTotal_safe {B truth n} (parity : GraphParity truth)
    (b : Aperture.Bridge.PR n) (s : Aperture.Bridge.PR (n+2))
    (xs : List NTerm) (hxs : xs.length=n+1)
    (hb : ∀ z : List NTerm,z.length=n → StandardProof B truth [total b z])
    (hs : ∀ z : List NTerm,z.length=n+2 → StandardProof B truth [total s z])
    (allow : Nat→Bool)
    (hbS : ∀ z h,(hb z h).leastAllowed allow=true)
    (hsS : ∀ z h,(hs z h).leastAllowed allow=true) :
    (recTotal parity b s xs hxs hb hs).leastAllowed allow=true := by
  cases xs with
  | nil=>simp at hxs
  | cons k xs=>simp [recTotal,id, *]
               all_goals repeat' first | assumption | strip_proof_cast | apply_proof_safety | constructor | simp [*]
attribute [simp] PRSource.recTotal_safe
derive_safety graphFunctional
attribute [simp] graphFunctional_safe
derive_safety graphEquation
attribute [simp] graphEquation_safe
namespace Candidates
attribute [local simp] goodBodyAt compBodyAt instArrow arrowDomainAt callCompAt
section
attribute [local simp] instGood
derive_safety goodElim
attribute [simp] goodElim_safe
derive_safety goodIntro
attribute [simp] goodIntro_safe
end
derive_safety compElim
attribute [simp] compElim_safe
derive_safety compIntro
attribute [simp] compIntro_safe
derive_safety arrowElim
attribute [simp] arrowElim_safe
derive_safety arrowIntro
attribute [simp] arrowIntro_safe
end Candidates
end ParameterFreeReaders.Buchholz.ID
