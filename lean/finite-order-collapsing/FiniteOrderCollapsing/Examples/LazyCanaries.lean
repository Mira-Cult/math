import FiniteOrderCollapsing.Lazy.LazyFlat
import FiniteOrderCollapsing.Examples.StagedCanaries
namespace FiniteTrace.LazyMajorant.Canaries
open FiniteTrace.LazyMajorant
-- Example: genuine polymorphic native query-iterator canary, not a
-- hand supplied ordinal. Include every original unary administrative step.
def canary := Aperture.Pure.S.app (.app .draw (.lam (.var 0))) (.lam (.var 0))
#eval (runShadow 3 100 (Shadow.start canary)).length
#eval auditPath canary (runShadow 3 100 (Shadow.start canary))
def polyCanary := StagedCanaries.closedExample
#eval (runShadow 2 1000 (Shadow.start polyCanary)).length
#eval auditPath polyCanary (runShadow 2 1000 (Shadow.start polyCanary))
example : auditPath canary (runShadow 3 100 (Shadow.start canary)) = true := by decide +kernel
example : auditPath polyCanary (runShadow 2 1000 (Shadow.start polyCanary)) = true := by decide +kernel

end FiniteTrace.LazyMajorant.Canaries
