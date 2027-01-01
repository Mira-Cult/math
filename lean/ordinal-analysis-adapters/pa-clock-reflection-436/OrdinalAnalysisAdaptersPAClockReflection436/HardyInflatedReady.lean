import OrdinalAnalysisAdaptersPAClockReflection436.HardyInflatedPayment
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA.LiteralDiagonal.StepDown
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]

theorem reserveGrowthStrict (c:M):c<ₚreserveGrowth c:=by
  have q:c≤ₚpow3 (mulM c (S c))⊕ₚc:=leParts' _ _
  exact leTrans (leSucc q) (leTrans (leStep _) (pow3Ge _))

/-- Complete numerical continuation guard after a paid inflated receipt.
The next state, not merely a scalar bound, is an actual prefix of the same
original run; remaining time is still an admitted terminal trace. -/
theorem inflationReceiptReady (t s p b k B l:M)(hb:b≠Z)(hc:lit 4≤ₚG s)
    (hp:stepAccept p)(top:topM p=rankM s)(base:baseM p≤ₚG s)
    (bottom:bottomM p=inflationLimit b)(dom:domainM (S k) (rankM s)=O)
    (term:F (runState t s)=Z)(hB:B≤ₚG s)(hl:l≤ₚG s):
    let i:=inflationReceiptTicks t s p b
    let u:=runState i s
    i≠Z∧i≤ₚt∧rankM u=inflationRank b∧domainM (S k) (rankM u)=O∧
      F (runState (t⊖ₚi) u)=Z∧G s<ₚG u∧
      pow3 (S (pow3 (mulM B (S l))⊕ₚB))≤ₚG u :=by
  dsimp only
  have h:=inflationReceiptPaid t s p b k hb hc hp top base bottom dom term
  let i:=inflationReceiptTicks t s p b
  let u:=runState i s
  have strict:G s<ₚG u:=leTrans (reserveGrowthStrict (G s)) h.2.2
  have nz:i≠Z:=by intro z;unfold u at strict;rw [z,runStateZero] at strict;exact notLT _ strict
  have eqTime:i⊕ₚ(t⊖ₚi)=t:=invSub _ _ h.1
  have rem:F (runState (t⊖ₚi) u)=Z:=by unfold u;rw [←runStateAdd,eqTime];exact term
  have hc0:O≤ₚG s:=by
    have h4:S (S (S (S Z)))≤ₚG s:=hc
    change S Z≤ₚG s
    exact leTrans (leStep (S Z)) (leTrans (leStep (S (S Z))) (leTrans (leStep (S (S (S Z)))) h4))
  exact ⟨nz,h.1,h.2.1,runStateDomain k s dom i,rem,strict,reserveReadiness _ B l _ hc0 hB hl h.2.2⟩

#print axioms reserveGrowthStrict
#print axioms inflationReceiptReady
end Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
