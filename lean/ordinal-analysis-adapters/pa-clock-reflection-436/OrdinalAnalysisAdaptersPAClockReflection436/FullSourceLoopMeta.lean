import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceLoopCap
import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceLoopResource
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceLoopShape
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceLoopDispatch
import OrdinalAnalysisAdaptersPAClockReflection436.ResourceReachCap
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.FullSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

open Induction in
theorem loopRawMeta (q d:M):cutM (UnifiedSource.wrappedLoop q d)≤ₚsyntaxBudget d∧accM (UnifiedSource.wrappedLoop q d)=Z:=by
  unfold UnifiedSource.wrappedLoop
  by_cases t:modeM q=lit 3
  · rw [ite_eq_left t]
    have f:=UnifiedSource.fields (lit 2) (NormalizedIdentity.normalM (innerM q)) d
    rw [f.2.2.2.1,f.2.2.2.2.1]
    unfold UnifiedSource.cutOf;rw [ite_eq_left rfl];exact ⟨leZ _,rfl⟩
  · rw [ite_eq_right t]
    exact ⟨(loopLeafFields q d).2.2.1 ▸ leR _,(loopLeafFields q d).2.2.2⟩

open Induction in
theorem ordinaryLoopPaddedMeta (p i d:M)(h:ProperLoop.SourceGuard p d):
    let q:=SmallPadding.padM (UnifiedSource.wrappedLoop (nextM p i) d) Z (ProperLoop.commonTail p) Z (triple (ResourceRank.count (nextM p i)))
    cutM q≤ₚsyntaxBudget d∧accM q=Z:=by
  dsimp only
  have w:=UnifiedSource.wrappedLoopProper p i d h
  have r:=w.2.1
  rw [ResourceRank.rankExact,scaledRankExact] at r
  have q:=SmallPadding.padProper UnifiedSource.leafCheckPR _ Z (ProperLoop.commonTail p) Z _ w.1 r
    (.inr ⟨rfl,ProperLoop.ordinaryChildLe p i h.1⟩) (fun lt=>False.elim (notLT _ lt))
  rw [q.2.2.2.1,q.2.2.2.2]
  exact loopRawMeta _ d

open Induction in
theorem ordinaryLoopPaddedCap (p i d N:M)(h:ProperLoop.SourceGuard p d)
    (old:coreCap leafCapPR (UnifiedSource.leafM (lit 4) p d)≤ₚN):
    coreCap leafCapPR (SmallPadding.padM (UnifiedSource.wrappedLoop (nextM p i) d) Z (ProperLoop.commonTail p) Z (triple (ResourceRank.count (nextM p i))))≤ₚN:=by
  exact SmallPadding.padCap leafCheckPR leafCapPR _ _ _ _ _ N (oldCore _ (UnifiedSource.loopOrdinaryPadded p i d h).1) (loopWrappedCap p i d N h old)

open Induction in
theorem resourceLoopPaddedCap (p d N:M)(h:ProperLoop.SourceGuard p d)(t:modeM p=O)
    (old:coreCap leafCapPR (UnifiedSource.leafM (lit 4) p d)≤ₚN)(one:O≤ₚN):
    coreCap leafCapPR (SmallPadding.padM (ProperLoop.resourcePred p Z) Z (ProperLoop.commonTail p) Z (S (S (nM p))))≤ₚN:=by
  have cap:=(oldCap4 p d N).mp old
  have pp:=UnifiedSource.loopResourcePadded p d h t
  dsimp only at pp
  have rawCap:coreCap leafCapPR (ProperLoop.resourcePred p Z)≤ₚN:=by
    rw [ProperLoop.resourcePredExact]
    have seed:(ProperLoop.resourceSeedM:M)=rank Z (lit 2):=by
      rw [rankZero,show (lit 2:M)=S (S Z) from rfl,copiesSucc,copiesSucc,copiesZero];rfl
    have v:validM (ProperLoop.resourceSeedM:M)=O:=by rw [seed];exact rankValid _ _
    have large:lessM (consN Z Z) (ProperLoop.resourceSeedM:M)=O:=by rw [seed,←ResourceIdentity.resourceRankExact];exact ResourceIdentity.resourceRankLarge
    exact resourceReachCap leafCapPR leafCheckPR _ _ _ v large one cap.2.2.2
  exact SmallPadding.padCap leafCheckPR leafCapPR _ _ _ _ _ N (oldCore _ pp.1) rawCap

open Induction in
theorem resourceLoopPaddedMeta (p d:M)(h:ProperLoop.SourceGuard p d)(t:modeM p=O):
    let q:=SmallPadding.padM (ProperLoop.resourcePred p Z) Z (ProperLoop.commonTail p) Z (S (S (nM p)))
    cutM q=Z∧accM q=Z:=by
  dsimp only
  have pp:=UnifiedSource.loopResourcePadded p d h t
  dsimp only at pp
  have seed:(ProperLoop.resourceSeedM:M)=rank Z (lit 2):=by
    rw [rankZero,show (lit 2:M)=S (S Z) from rfl,copiesSucc,copiesSucc,copiesZero];rfl
  have v:validM (ProperLoop.resourceSeedM:M)=O:=by rw [seed];exact rankValid _ _
  have large:lessM (consN Z Z) (ProperLoop.resourceSeedM:M)=O:=by rw [seed,←ResourceIdentity.resourceRankExact];exact ResourceIdentity.resourceRankLarge
  have hq:=resourceReachProper UnifiedSource.leafCheckPR (nM p) (ProperLoop.resourceSeedM:M) v large
  rw [←ProperLoop.resourcePredExact p Z] at hq
  have ord:ordM (ProperLoop.resourcePred p Z)=rank Z (S (S (nM p))):=by rw [ProperLoop.resourcePredExact,ProperLoop.resourceSeedM,resourceReachFinite,rankZero]
  have room:S (S (nM p))≤ₚProperLoop.commonTail p:=by
    cases h.1.1 with
    | loop x a n w ha hb hs=>rw [(Induction.nodeFields (Z:M) x a n w).1] at t;exact False.elim (Equations.nz _ t.symm)
    | witness x a n w ha hp hq hs=>rw [(Induction.nodeFields (O:M) x a n w).2.2.2.1];exact ProperLoop.witnessResourceLe x a n w
    | conj x a n w ha hp hq hc=>rw [(Induction.nodeFields (lit 2:M) x a n w).1] at t;exact False.elim (nL 2 1 (by decide) t)
    | identity q hv=>rw [show modeM (pairN (lit 3) q)=lit 3 from fstPair _ _] at t;exact False.elim (nL 3 1 (by decide) t)
  have pad:=SmallPadding.padProper UnifiedSource.leafCheckPR _ Z (ProperLoop.commonTail p) Z (S (S (nM p))) hq.1 ord (.inr ⟨rfl,room⟩) (fun h=>False.elim (notLT _ h))
  rw [pad.2.2.2.1,pad.2.2.2.2]
  exact hq.2

#print axioms ordinaryLoopPaddedCap
#print axioms resourceLoopPaddedCap
#print axioms resourceLoopPaddedMeta
end PALogic.Spec.PA.Signed.Preproof.FullSource
