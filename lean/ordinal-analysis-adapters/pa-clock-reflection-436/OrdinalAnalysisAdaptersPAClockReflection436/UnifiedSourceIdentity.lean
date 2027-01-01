import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceAdmission
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.UnifiedSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open OrdinalProperties.Goodstein.Model BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
local notation "oneOrd"=>consN (Z:M) Z
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)
private theorem identityOrd (s d:M):ordM (leafM (lit 2) s d)=NormalizedIdentity.rankM s:=by
  rw [(fields (lit 2) s d).2.2.1];unfold ordOf
  rw [ite_eq_right (show (lit 2:M)≠Z from Equations.nz _),ite_eq_right (show (lit 2:M)≠O from nL 2 1 (by decide)),ite_eq_left rfl]
private theorem identityEnd (s d:M):endM (leafM (lit 2) s d)=NormalizedIdentity.endM s:=by
  rw [(fields (lit 2) s d).2.1];unfold endOf
  rw [ite_eq_right (show (lit 2:M)≠Z from Equations.nz _),ite_eq_right (show (lit 2:M)≠O from nL 2 1 (by decide)),ite_eq_left rfl]

open ResourceIdentity in
theorem resourceOutput (s i:M)(h:Valid s)(t:nextKind s i=O):
    nextPayload s i=resourceLeaf (Identity.branchWitness (NormalizedIdentity.original s) i):=by
  rcases NormalizedIdentity.casesValid s h.1 with ⟨p,hp,rfl⟩|⟨p,j,hp,x,rfl⟩
  · rw [nextPayloadNormal,ite_eq_left t,(NormalizedIdentity.normalFields p).2.1]
  · rw [nextKindPending] at t
    exact False.elim (Equations.nz _ t.symm)

open ResourceIdentity in
noncomputable def identityRawChild (s i d:M):M:=
  if nextKind s i=O then nextPayload s i else leafM (lit 2) (nextPayload s i) d

open ResourceIdentity in
theorem identityRawProper (s i d:M)(h:Valid s)(live:NormalizedIdentity.Live s i):
    properCore leafCheckPR (identityRawChild s i d) ∧
    ordM (identityRawChild s i d)=nextRank s i ∧ endM (identityRawChild s i d)=nextEnd s i:=by
  unfold identityRawChild
  rw [nextRankExact,nextEndExact]
  by_cases t:nextKind s i=O
  · rw [ite_eq_left t,ite_eq_left t,ite_eq_left t]
    rw [resourceOutput s i h t]
    exact ⟨properResourceIntro leafCheckPR _ _ _ resourceRankValid resourceRankLarge (.inl rfl),(resourceLeafFields _).2.2.1,rfl⟩
  · rw [ite_eq_right t,ite_eq_right t,ite_eq_right t]
    have z:nextKind s i=Z:=(kindCases s i h).resolve_right t
    exact ⟨leafProper _ _ _ (.inr (.inr (.inl ⟨rfl,identityChildValid s i h live z⟩))),identityOrd _ _,identityEnd _ _⟩

open ResourceIdentity in
noncomputable def identityEqualChild (s i d:M):M:=
  if F (ResourceIdentity.ruleM s i)=lit 1∨F (ResourceIdentity.ruleM s i)=lit 4 then
    SmallPadding.padM (identityRawChild s i d) Z (commonTail s i) Z (childTail s i)
  else identityRawChild s i d

open ResourceIdentity in
theorem identityEqualProper (s i d c:M)(h:Valid s)(live:NormalizedIdentity.Live s i):
    let q:=identityEqualChild s i d
    properCore leafCheckPR q∧ordM q=equalRank s i∧endM q=nextEnd s i∧
    ReceiptInfo (equalReceipt s i) (NormalizedIdentity.rankM s)
      (if F (ResourceIdentity.ruleM s i)=lit 4 then appendM (appendM (ordM q) oneOrd) oneOrd else appendM (ordM q) oneOrd) c:=by
  dsimp only
  have raw:=identityRawProper s i d h live
  have endpoint:properCore leafCheckPR (identityEqualChild s i d)∧ordM (identityEqualChild s i d)=equalRank s i∧endM (identityEqualChild s i d)=nextEnd s i:=by
    unfold identityEqualChild
    by_cases t:F (ResourceIdentity.ruleM s i)=lit 1∨F (ResourceIdentity.ruleM s i)=lit 4
    · rw [ite_eq_left t,equalRankExact,ite_eq_left t]
      have eq:=equalCoordinates s i h live t
      have pad:=SmallPadding.padProper leafCheckPR _ Z (commonTail s i) Z (childTail s i) raw.1
        (raw.2.1.trans eq.1) (.inr ⟨rfl,eq.2.1⟩) (fun h=>False.elim (notLT _ h))
      exact ⟨pad.1,pad.2.1,pad.2.2.1.trans raw.2.2⟩
    · rw [ite_eq_right t,equalRankExact,ite_eq_right t];exact raw
  refine ⟨endpoint.1,endpoint.2.1,endpoint.2.2,?_⟩
  rw [endpoint.2.1]
  exact equalStepReceipt s i c h live

#print axioms identityRawProper
#print axioms identityEqualProper
end PALogic.Spec.PA.Signed.Preproof.UnifiedSource
