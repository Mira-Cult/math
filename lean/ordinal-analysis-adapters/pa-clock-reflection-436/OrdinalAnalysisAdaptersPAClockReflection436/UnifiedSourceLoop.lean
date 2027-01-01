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

open Induction in
theorem loopIdentityPhase (p i:M)(h:ProperLoop.LiveGuard p)(t:modeM (nextM p i)=lit 3):
    Identity.phM (innerM (nextM p i))=Z:=by
  have live:=h.2.1
  cases h.1 with
  | loop x a n w ha hb hs =>
    rcases casesZS n with z|⟨u,e⟩
    · rw [z,loopZeroNext]
      unfold innerM
      change Identity.phM (G (pairN (lit 3) _))=Z
      rw [sndPair]
      exact (Identity.nodeFields _ _ _ _).1
    · rw [e,loopSuccNext] at t
      by_cases z:i=Z
      · rw [ite_eq_left z,(Induction.nodeFields (Z:M) x a u _).1] at t;exact False.elim (Equations.nz _ t.symm)
      · rw [ite_eq_right z,(Induction.nodeFields (O:M) x a u _).1] at t;exact False.elim (nL 1 3 (by decide) t)
  | witness x a n w ha hp hq hs =>
    rw [witnessNext,(Induction.nodeFields (lit 2:M) x a n _).1] at t
    exact False.elim (nL 2 3 (by decide) t)
  | conj x a n w ha hp hq hc=>
    rw [conjNext]
    by_cases z:i=Z
    · rw [ite_eq_left z];unfold innerM;change Identity.phM (G (pairN (lit 3) _))=Z;rw [sndPair];exact (Identity.nodeFields _ _ _ _).1
    · rw [ite_eq_right z];unfold innerM;change Identity.phM (G (pairN (lit 3) _))=Z;rw [sndPair];exact (Identity.nodeFields _ _ _ _).1
  | identity q hv=>
    rw [show modeM (pairN (lit 3) q)=lit 3 from fstPair _ _] at live
    exact False.elim (notLT _ live)

open Induction in
noncomputable def wrappedLoop (q d:M):M:=if modeM q=lit 3 then leafM (lit 2) (NormalizedIdentity.normalM (innerM q)) d else leafM (lit 4) q d

open Induction in
theorem wrappedLoopProper (p i d:M)(h:ProperLoop.SourceGuard p d):
    let q:=nextM p i
    properCore leafCheckPR (wrappedLoop q d) ∧
    ordM (wrappedLoop q d)=ResourceRank.rankM q∧
    Preproof.endM (wrappedLoop q d)=Induction.endM q:=by
  dsimp only
  rcases ProperLoop.ordinarySourceGuard p i d h with ⟨t,hi⟩|hs
  · unfold wrappedLoop
    rw [ite_eq_left t]
    refine ⟨leafProper _ _ _ (.inr (.inr (.inl ⟨rfl,ResourceIdentity.initialValid _ hi (loopIdentityPhase p i h.1 t)⟩))),?_,?_⟩
    · rw [(fields (lit 2) _ _).2.2.1];unfold ordOf
      rw [ite_eq_right (show (lit 2:M)≠Z from Equations.nz _),ite_eq_right (show (lit 2:M)≠O from nL 2 1 (by decide)),ite_eq_left rfl,NormalizedIdentity.rankNormal,ResourceRank.rankExact,ResourceRank.countExact,ResourceRank.reserveAt,ite_eq_right (fun e=>notLT _ (leTrans (t ▸ e) (leStep _))),addZ,Induction.countExact,t]
      simp [show (lit 3:M)≠Z from Equations.nz _,show (lit 3:M)≠O from nL 3 1 (by decide),nL 3 2 (by decide)]
    · rw [(fields (lit 2) _ _).2.1];unfold endOf
      rw [ite_eq_right (show (lit 2:M)≠Z from Equations.nz _),ite_eq_right (show (lit 2:M)≠O from nL 2 1 (by decide)),ite_eq_left rfl,NormalizedIdentity.endNormal,Induction.endExact,t]
      simp [show (lit 3:M)≠Z from Equations.nz _,show (lit 3:M)≠O from nL 3 1 (by decide),nL 3 2 (by decide)]
  · have nt:modeM (nextM p i)≠lit 3:=fun e=>notLT _ (e ▸ hs.1.2.1)
    unfold wrappedLoop
    rw [ite_eq_right nt]
    refine ⟨leafProper _ _ _ (.inr (.inr (.inr (.inr ⟨rfl,hs⟩)))),?_,?_⟩
    · rw [(fields (lit 4) _ _).2.2.1];unfold ordOf
      rw [ite_eq_right (show (lit 4:M)≠Z from Equations.nz _),ite_eq_right (show (lit 4:M)≠O from nL 4 1 (by decide)),ite_eq_right (nL 4 2 (by decide)),ite_eq_right (nL 4 3 (by decide)),ite_eq_left rfl]
    · rw [(fields (lit 4) _ _).2.1];unfold endOf
      rw [ite_eq_right (show (lit 4:M)≠Z from Equations.nz _),ite_eq_right (show (lit 4:M)≠O from nL 4 1 (by decide)),ite_eq_right (nL 4 2 (by decide)),ite_eq_right (nL 4 3 (by decide)),ite_eq_left rfl]

open Induction in
theorem loopOrdinaryPadded (p i d:M)(h:ProperLoop.SourceGuard p d):
    let q:=SmallPadding.padM (wrappedLoop (nextM p i) d) Z (ProperLoop.commonTail p) Z (triple (ResourceRank.count (nextM p i)))
    properCore leafCheckPR q ∧ ordM q=ProperLoop.commonRank p ∧ Preproof.endM q=Induction.endM (nextM p i):=by
  dsimp only
  have w:=wrappedLoopProper p i d h
  have r:=w.2.1
  rw [ResourceRank.rankExact,scaledRankExact] at r
  have q:=SmallPadding.padProper leafCheckPR _ Z (ProperLoop.commonTail p) Z _ w.1 r
    (.inr ⟨rfl,ProperLoop.ordinaryChildLe p i h.1⟩) (fun lt=>False.elim (notLT _ lt))
  exact ⟨q.1,q.2.1.trans (ProperLoop.commonRankExact p).symm,q.2.2.1.trans w.2.2⟩

#print axioms wrappedLoopProper
#print axioms loopOrdinaryPadded
end PALogic.Spec.PA.Signed.Preproof.UnifiedSource
