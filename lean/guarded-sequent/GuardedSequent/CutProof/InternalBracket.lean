import GuardedSequent.CutProof.InternalData
import GuardedSequent.Automation.TargetScopePlan

declare_target_bracket RichGentzen.Internal

namespace RichGentzen.Internal
variable {k : Nat} {a : E}
-- This result belongs only to the internal cut-free carrier.
theorem identity (h : OK k [] a .fm) : CF k [.pos a,.neg a] :=
  (own h).identity
#print axioms fundamental
#print axioms identity
end RichGentzen.Internal
