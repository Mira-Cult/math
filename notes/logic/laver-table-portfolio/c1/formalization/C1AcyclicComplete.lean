import Lean
import C1DynnikovCertificate
namespace C1AcyclicComplete
open C1BraidBridge C1Dynnikov C1DynnikovCertificate C1Canonical

-- No unresolved mathematical premises: the local coordinate braid action,
-- sigma_1 positivity, the free comparison and interpolation proofs all
-- compose through explicit kernel-checked declarations.
theorem sigma_nontrivial : SigmaPosNontrivial :=
  sigma_nontrivial_of_yb exact_yb
theorem braid_shelf_acyclic : C1CancellationFragment.Irreflex shelf :=
  shelf_acyclic sigma_nontrivial
theorem free_cancellation : FreeCancellation :=
  free_cancel_of_sigma_positive sigma_nontrivial
theorem canonical_C1_elementary {n : Nat}
    (f : C1Elementarity.Formula n) (z : C1) (env : Fin n → C1) :
    C1Elementarity.Formula.sat cMul (C1Elementarity.applyEnv cMul z env) f ↔
    C1Elementarity.Formula.sat cMul env f :=
  canonical_elementary free_cancellation f z env

#print axioms sigma_nontrivial
#print axioms braid_shelf_acyclic
#print axioms free_cancellation
#print axioms canonical_C1_elementary
end C1AcyclicComplete

