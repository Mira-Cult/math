import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceLeafGuard
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof.UnifiedSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.Induction
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
local notation "oneOrd"=>consN (Z:M) Z
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)
private theorem nzL (a:Nat)(h:a≠0):(lit a:M)≠Z:=fun e=>h (litInjective a 0 e)

theorem mpRankLarge {d:M} (p:M)(h:NormalizedMP.Guard p d)(live:MP.modeM p<ₚlit 3):
    lessM oneOrd (NormalizedMP.rankM p)=O:=by
  rw [NormalizedMP.rankExact]
  apply SourceLeaf.scaledRankLarge
  have hv:=h.1
  cases hv with
  | stage0 s h tag=>rw [NormalizedMP.coeff0];exact .inl (Equations.nz _)
  | stage1 s vh tag=>
    rw [show NormalizedMP.coeff (pairN O s)=MP.twice (F (MP.proofM s)) from NormalizedMP.coeff1 s]
    left;intro z
    have e:F (MP.proofM s)≤ₚZ:=z ▸ leParts (F (MP.proofM s)) (F (MP.proofM s))
    unfold LEq at e;rw [subZ] at e
    exact (proofRead vh).1 e
  | stage2 s h tag =>
    rw [NormalizedMP.count2];right
    unfold MP.conjCount
    exact Equations.nz _
  | source s h=>
    rw [show MP.modeM (pairN (lit 3) s)=lit 3 from fstPair _ _] at live
    exact False.elim (notLT _ live)
  | identity s h=>
    rw [show MP.modeM (pairN (lit 4) s)=lit 4 from fstPair _ _] at live
    exact False.elim (notLT _ (leTrans live (leStep _)))

theorem inductionRankLarge {d:M} (p:M)(h:ProperLoop.SourceGuard p d):lessM oneOrd (ResourceRank.rankM p)=O:=by
  rw [ResourceRank.rankExact]
  apply SourceLeaf.scaledRankLarge
  right
  rw [ResourceRank.countExact]
  have hv:=h.1.1
  have live:=h.1.2.1
  have cnt:Induction.countM p≠Z:=by
    cases hv with
    | loop x a n w ha hb hs=>
      obtain ⟨t,_,ar,nr,_⟩:=Induction.nodeFields (Z:M) x a n w
      rw [Induction.countExact,t,ar,nr,ite_eq_left rfl]
      rw [addSucc];exact Equations.nz _
    | witness x a n w ha hp hq hs=>
      obtain ⟨t,_,ar,_,_⟩:=Induction.nodeFields (O:M) x a n w
      rw [Induction.countExact,t,ar,ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_left rfl];exact Equations.nz _
    | conj x a n w ha hp hq hc=>
      obtain ⟨t,_,ar,_,_⟩:=Induction.nodeFields (lit 2:M) x a n w
      rw [Induction.countExact,t,ar,ite_eq_right (nzL 2 (by decide)),ite_eq_right (show (lit 2:M)≠O from nL 2 1 (by decide)),ite_eq_left rfl];exact Equations.nz _
    | identity q hv=>
      rw [show Induction.modeM (pairN (lit 3) q)=lit 3 from fstPair _ _] at live
      exact False.elim (notLT _ live)
  intro z
  have e:Induction.countM p≤ₚZ:=z ▸ leParts (Induction.countM p) (ResourceRank.reserve p)
  unfold LEq at e;rw [subZ] at e;exact cnt e

theorem leafProper (t s d:M)(h:Guard t s d):properCore leafCheckPR (leafM t s d):=by
  obtain ⟨tag7,_,ho,_,ha,_,_,_⟩:=fields t s d
  apply SourceLeaf.checkedLeafProper leafCheckPR _ tag7 (leafAdmitted _ _ _ h)
  · rw [ho]
    rcases h with ⟨r,g⟩|⟨r,g⟩|⟨r,g⟩|⟨r,g⟩|⟨r,g⟩
    · rw [r];unfold ordOf
      rw [ite_eq_left rfl,SourceLeaf.frameRankExact,scaledRankExact];exact rankValid _ _
    · rw [r];unfold ordOf
      rw [ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_left rfl]
      exact NormalizedMP.rankValid _
    · rw [r];unfold ordOf
      rw [ite_eq_right (nzL 2 (by decide)),ite_eq_right (show (lit 2:M)≠O from nL 2 1 (by decide)),ite_eq_left rfl]
      exact NormalizedIdentity.rankValid _ g.1
    · rw [r];unfold ordOf
      rw [ite_eq_right (nzL 3 (by decide)),ite_eq_right (show (lit 3:M)≠O from nL 3 1 (by decide)),ite_eq_right (nL 3 2 (by decide)),ite_eq_left rfl,ProperPrefix.rankExact,scaledRankExact]
      exact rankValid _ _
    · rw [r];unfold ordOf
      rw [ite_eq_right (nzL 4 (by decide)),ite_eq_right (show (lit 4:M)≠O from nL 4 1 (by decide)),ite_eq_right (nL 4 2 (by decide)),ite_eq_right (nL 4 3 (by decide)),ite_eq_left rfl,ResourceRank.rankExact,scaledRankExact]
      exact rankValid _ _
  · rw [ho]
    rcases h with ⟨r,g⟩|⟨r,g⟩|⟨r,g⟩|⟨r,g⟩|⟨r,g⟩
    · rw [r];unfold ordOf;rw [ite_eq_left rfl];exact SourceLeaf.frameRankLarge _
    · rw [r];unfold ordOf;rw [ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_left rfl]
      exact mpRankLarge _ g.1 g.2.1
    · rw [r];unfold ordOf
      rw [ite_eq_right (nzL 2 (by decide)),ite_eq_right (show (lit 2:M)≠O from nL 2 1 (by decide)),ite_eq_left rfl]
      exact SourceLeaf.identityRankLarge _ g.1
    · rw [r];unfold ordOf
      rw [ite_eq_right (nzL 3 (by decide)),ite_eq_right (show (lit 3:M)≠O from nL 3 1 (by decide)),ite_eq_right (nL 3 2 (by decide)),ite_eq_left rfl,ProperPrefix.rankExact]
      exact SourceLeaf.scaledRankLarge _ _ (.inl (nzL 2 (by decide)))
    · rw [r];unfold ordOf
      rw [ite_eq_right (nzL 4 (by decide)),ite_eq_right (show (lit 4:M)≠O from nL 4 1 (by decide)),ite_eq_right (nL 4 2 (by decide)),ite_eq_right (nL 4 3 (by decide)),ite_eq_left rfl]
      exact inductionRankLarge _ g
  · exact .inl ha

#print axioms leafProper
end PALogic.Spec.PA.Signed.Preproof.UnifiedSource
