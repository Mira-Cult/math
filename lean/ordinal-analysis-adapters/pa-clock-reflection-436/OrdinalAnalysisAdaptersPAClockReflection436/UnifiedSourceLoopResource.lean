import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceLoop
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof.UnifiedSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
local notation "oneOrd"=>consN (Z:M) Z
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)
open Induction in
theorem loopResourcePadded (p d:M)(h:ProperLoop.SourceGuard p d)(t:modeM p=O):
    let q:=SmallPadding.padM (ProperLoop.resourcePred p Z) Z (ProperLoop.commonTail p) Z (S (S (nM p)))
    properCore leafCheckPR q∧ordM q=ProperLoop.commonRank p∧cutM q=Z∧
      subSeq (Preproof.endM q) (consN (pairN (lit 2) (nM p)) (wM p)):=by
  have v:=h.1.1
  cases v with
  | loop x a n w ha hb hs=>
    rw [(Induction.nodeFields (Z:M) x a n w).1] at t
    exact False.elim (Equations.nz _ t.symm)
  | witness x a n w ha hp hq hs=>
    dsimp only
    have r:=h.1.2.2
    rw [(Induction.nodeFields (O:M) x a n w).2.2.2.2] at r
    have rp:=ProperLoop.resourcePaid leafCheckPR x a n w Z r
    dsimp only at rp
    have f:=Induction.nodeFields (O:M) x a n w
    rw [f.2.2.2.1,f.2.2.2.2]
    have ord:ordM (ProperLoop.resourcePred (Induction.nodeM O x a n w) Z)=rank Z (S (S n)):=by
      rw [ProperLoop.resourcePredExact,f.2.2.2.1,ProperLoop.resourceSeedM,resourceReachFinite,rankZero]
    have pad:=SmallPadding.padProper leafCheckPR _ Z (ProperLoop.commonTail (Induction.nodeM O x a n w)) Z (S (S n)) rp.1 ord
      (.inr ⟨rfl,ProperLoop.witnessResourceLe x a n w⟩) (fun h=>False.elim (notLT _ h))
    refine ⟨pad.1,pad.2.1.trans (ProperLoop.commonRankExact _).symm,pad.2.2.2.1.trans rp.2.1,?_⟩
    rw [pad.2.2.1];exact rp.2.2.2
  | conj x a n w ha hp hq hc=>
    rw [(Induction.nodeFields (lit 2:M) x a n w).1] at t
    exact False.elim (nL 2 1 (by decide) t)
  | identity q hv=>
    rw [show modeM (pairN (lit 3) q)=lit 3 from fstPair _ _] at t
    exact False.elim (nL 3 1 (by decide) t)

#print axioms loopResourcePadded
end PALogic.Spec.PA.Signed.Preproof.UnifiedSource
