import OrdinalAnalysisAdaptersBuchholzPi11Proof436.EnvBindOracleReady
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric
open PRSource (graphAtom graphBody)
open Candidates (PRAReady envConsPR)
open Candidates.ND (Derives)
variable {B : Bank} {truth : Nat→List Nat→Bool} {history : PR 2} {op : PR 3}
theorem envExOracleEquiv_ready (parity : PRSource.GraphParity truth) (F : Formula) (j : Nat)
    (ih : ∀ e σ W,LookupEquiv B truth F.free e σ ((F.subst σ).replace j W) (envEvalOracle F j W e))
    (ihR : ∀ e σ W,(ih e σ W).ready history op) (e : NTerm) (σ : Nat→NTerm) (W : Formula) :
    (envExOracleEquiv parity F j ih e σ W).ready history op := by
  constructor
  · unfold envExOracleEquiv
    apply Candidates.ND.existsElim_ready
    · apply Candidates.ND.hyp_ready
    · repeat' first
      | strip_ready_cast
      | strip_ready_id
      | apply Candidates.ND.existsIntro_ready
      | apply Candidates.withGraph_ready
      | apply Candidates.ND.andIntro_ready
      | apply LookupEquiv.applyForward_ready
      | exact ihR _ _ _
      | apply PRAReady.consLookupProof
      | apply Candidates.ND.hyp_ready
      | intro_ready_aux
      | rfl
      | rw [replaceRenameEnv]
      | rw [envEvalRename]
      | rw [replaceAtEnv]
      | rw [envQuantInnerAt]
      | rw [envQuantInnerRename]
      | rw [envQuantValueAt]
      | rw [sourceBodyRename]
  · unfold envExOracleEquiv
    apply Candidates.ND.existsElim_ready
    · apply Candidates.ND.hyp_ready
    · repeat' first
      | strip_ready_cast
      | strip_ready_id
      | apply Candidates.ND.existsElim_ready
      | apply Candidates.ND.existsIntro_ready
      | apply LookupEquiv.applyBackward_ready
      | exact ihR _ _ _
      | apply PRAReady.consLookupProof
      | apply Candidates.ND.andLeft_ready
      | apply Candidates.ND.andRight_ready
      | apply Candidates.ND.hyp_ready
      | intro_ready_aux
      | rfl
      | rw [replaceRenameEnv]
      | rw [replaceAtEnv]
      | rw [sourceBodyDoubleAt]
#print axioms envExOracleEquiv_ready
end ParameterFreeReaders.Buchholz.ID.ND
