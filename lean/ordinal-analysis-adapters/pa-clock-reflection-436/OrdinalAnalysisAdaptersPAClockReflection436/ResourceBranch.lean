import OrdinalAnalysisAdaptersPAClockReflection436.ResourceMembers
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model PALogic.Spec.PA.Signed
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

/-- Every genuine local premise of an ordinary logical rule whose
new formula is not an absence literal has weakly smaller negative
resource maximum, even when the premise duplicates or drops context. -/
theorem resourceOrdinaryBranch (b w child:M)(hn:F b≠lit 3)(h:unaryIntro b w child):
    resourceBound child≤ₚresourceBound w := by
  have t:=resourceSubset _ _ h
  rw [resourceCons,ite_eq_right hn] at t
  exact t

/-- A universal/resource branch may add precisely one new negative
resource index i. It never contains a hidden larger resource. -/
theorem resourceUniversalBranch (b i w child:M)(hn:F b≠lit 3)
    (h:subSeq child (consN (pairN (lit 3) i) (consN b w))):
    resourceBound child≤ₚnormMax i (resourceBound w) := by
  have t:=resourceSubset _ _ h
  rw [resourceCons,fstPair,ite_eq_left rfl,sndPair,resourceCons,ite_eq_right hn] at t
  exact t

theorem resourceAbsenceBranch (i w child:M)
    (h:unaryIntro (pairN (lit 3) i) w child):
    resourceBound child≤ₚnormMax i (resourceBound w) := by
  have t:=resourceSubset _ _ h
  rw [resourceCons,fstPair,ite_eq_left rfl,sndPair] at t
  exact t
#print axioms resourceOrdinaryBranch
#print axioms resourceUniversalBranch
#print axioms resourceAbsenceBranch
end PALogic.Spec.PA.Signed.Preproof
