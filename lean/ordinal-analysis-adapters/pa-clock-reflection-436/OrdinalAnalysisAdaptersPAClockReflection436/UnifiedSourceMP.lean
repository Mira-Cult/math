import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceAdmission
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof.UnifiedSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
local notation "oneOrd"=>consN (Z:M) Z
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem oldLeaf (t s d:M)(h:t=Z∨t=O∨t=lit 2):leafM t s d=SourceLeaf.leafM t s d:=by
  rw [leafRead,SourceLeaf.leafNodeFields]
  unfold endOf ordOf cutOf SourceLeaf.endOf SourceLeaf.ordOf SourceLeaf.cutOf
  rcases h with a|a|a
  · simp [a]
  · simp only [a,show (O:M)≠Z from Equations.nz _,ite_false,ite_true]
  · simp only [a,show (lit 2:M)≠Z from Equations.nz _,show (lit 2:M)≠O from nL 2 1 (by decide),ite_false,ite_true]

theorem wrapMPRead {k:Nat}(q d:PR k)(v:Fin k→M):eval (wrapMP q d) v=SourceLeaf.wrapMPM (eval q v) (eval d v):=by
  unfold wrapMP
  simp only [eqIfE',oneE,constE,leafNodeRead,Equations.zero,NormalizedIdentity.normal,pairE]
  rw [SourceLeaf.wrapMPExact]
  change (if MP.modeM (eval q v)=lit 3 then
      nodeM (lit 7) (endOf Z (MP.payloadM (eval q v))) (ordOf Z (MP.payloadM (eval q v))) (cutOf Z (eval d v)) Z (pairN Z (MP.payloadM (eval q v))) (eval d v) Z Z
    else if MP.modeM (eval q v)=lit 4 then
      nodeM (lit 7) (endOf (lit 2) (NormalizedIdentity.normalM (MP.payloadM (eval q v)))) (ordOf (lit 2) (NormalizedIdentity.normalM (MP.payloadM (eval q v)))) (cutOf (lit 2) (eval d v)) Z
        (pairN (lit 2) (NormalizedIdentity.normalM (MP.payloadM (eval q v)))) (eval d v) Z Z
    else nodeM (lit 7) (endOf O (eval q v)) (ordOf O (eval q v)) (cutOf O (eval d v)) Z (pairN O (eval q v)) (eval d v) Z Z)=_
  by_cases h3:MP.modeM (eval q v)=lit 3
  · rw [ite_eq_left h3,ite_eq_left h3,←leafRead,oldLeaf _ _ _ (.inl rfl)]
  · rw [ite_eq_right h3,ite_eq_right h3]
    by_cases h4:MP.modeM (eval q v)=lit 4
    · rw [ite_eq_left h4,ite_eq_left h4,←leafRead,oldLeaf _ _ _ (.inr (.inr rfl))]
    · rw [ite_eq_right h4,ite_eq_right h4,←leafRead]
      exact oldLeaf _ _ _ (.inr (.inl rfl))

theorem identityPhase (p i:M)(h:MP.Valid p)(live:MP.modeM p<ₚlit 3)
    (t:MP.modeM (GroundedMP.nextM p i)=lit 4):
    Identity.phM (MP.payloadM (GroundedMP.nextM p i))=Z:=by
  cases h with
  | stage0 s h tag=>
    rw [GroundedMP.nextExact,show MP.modeM (pairN Z s)=Z from fstPair _ _,show MP.payloadM (pairN Z s)=s from sndPair _ _,ite_eq_left rfl] at t
    by_cases z:i=Z
    · rw [ite_eq_left z,show MP.modeM (pairN (lit 3) (GroundedMP.firstChild s))=lit 3 from fstPair _ _] at t
      exact False.elim (nL 3 4 (by decide) t)
    · rw [ite_eq_right z,show MP.modeM (pairN (lit 1) s)=lit 1 from fstPair _ _] at t
      exact False.elim (nL 1 4 (by decide) t)
  | stage1 s h tag=>
    rw [GroundedMP.nextExact,show MP.modeM (pairN O s)=O from fstPair _ _,show MP.payloadM (pairN O s)=s from sndPair _ _,ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_left (show (O:M)=lit 1 from rfl)] at t
    by_cases z:i=Z
    · rw [ite_eq_left z,show MP.modeM (pairN (lit 3) (GroundedMP.secondChild s))=lit 3 from fstPair _ _] at t
      exact False.elim (nL 3 4 (by decide) t)
    · rw [ite_eq_right z,show MP.modeM (pairN (lit 2) s)=lit 2 from fstPair _ _] at t
      exact False.elim (nL 2 4 (by decide) t)
  | stage2 s h tag=>
    rw [GroundedMP.nextExact,show MP.modeM (pairN (lit 2) s)=lit 2 from fstPair _ _,show MP.payloadM (pairN (lit 2) s)=s from sndPair _ _,ite_eq_right (show (lit 2:M)≠Z from Equations.nz _),ite_eq_right (nL 2 1 (by decide)),ite_eq_left rfl]
    by_cases z:i=Z
    · rw [ite_eq_left z];unfold MP.payloadM;change Identity.phM (G (pairN (lit 4) _))=Z;rw [sndPair]
      exact (Identity.nodeFields _ _ _ _).1
    · rw [ite_eq_right z];unfold MP.payloadM;change Identity.phM (G (pairN (lit 4) _))=Z;rw [sndPair]
      exact (Identity.nodeFields _ _ _ _).1
  | source s h=>
    rw [show MP.modeM (pairN (lit 3) s)=lit 3 from fstPair _ _] at live
    exact False.elim (notLT _ live)
  | identity s h=>
    rw [show MP.modeM (pairN (lit 4) s)=lit 4 from fstPair _ _] at live
    exact False.elim (notLT _ (leTrans live (leStep _)))

theorem wrappedMPProper (p i d:M)(h:Guard1 p d):
    let q:=GroundedMP.nextM p i
    properCore leafCheckPR (SourceLeaf.wrapMPM q d) ∧
      endM (SourceLeaf.wrapMPM q d)=GroundedMP.endM q∧
      ordM (SourceLeaf.wrapMPM q d)=NormalizedMP.rankM q ∧
      member (pairN (lit 3) (crossBudget d)) (endM (SourceLeaf.wrapMPM q d)) :=by
  dsimp only
  have g:=NormalizedMP.guardStep p i d h.1
  have old:=SourceLeaf.wrapMPPreserves _ _ g
  have b:=SourceLeaf.wrappedMPMarkerRetained p i d (crossBudget d) h.1 h.2.1 h.2.2.1
  have z:=SourceLeaf.wrappedMPMarkerRetained p i d Z h.1 h.2.1 h.2.2.2
  refine ⟨?_,old.2.1,old.2.2,b⟩
  rw [SourceLeaf.wrapMPExact]
  rcases (NormalizedMP.validAt _).mp ((NormalizedMP.validExact _).mpr g.1) with ⟨t,hi⟩|⟨t,hs⟩|⟨t,hs,ht⟩
  · rw [t,ite_eq_right (nL 4 3 (by decide)),ite_eq_left rfl,←oldLeaf _ _ _ (.inr (.inr rfl))]
    exact leafProper _ _ _ (.inr (.inr (.inl ⟨rfl,ResourceIdentity.initialValid _ hi (identityPhase p i h.1.1 h.2.1 t)⟩)))
  · rw [t,ite_eq_left rfl,←oldLeaf _ _ _ (.inl rfl)]
    have b':G (MP.proofM (MP.payloadM (GroundedMP.nextM p i)))≤ₚd:=g.2.resolve_left (fun e=>nL 3 4 (by decide) (t.symm.trans e))
    rw [SourceLeaf.wrapMPExact,t,ite_eq_left rfl,←oldLeaf _ _ _ (.inl rfl),(fields (Z:M) _ d).2.1] at b z
    unfold endOf at b z
    rw [ite_eq_left rfl] at b z
    exact leafProper _ _ _ (.inl ⟨rfl,hs,b',b,z⟩)
  · have n3:MP.modeM (GroundedMP.nextM p i)≠lit 3:=fun e=>notLT _ (e ▸ t)
    have n4:MP.modeM (GroundedMP.nextM p i)≠lit 4:=fun e=>notLT _ (leTrans (e ▸ t) (leStep _))
    rw [ite_eq_right n3,ite_eq_right n4,←oldLeaf _ _ _ (.inr (.inl rfl))]
    rw [SourceLeaf.wrapMPExact,ite_eq_right n3,ite_eq_right n4,←oldLeaf _ _ _ (.inr (.inl rfl)),(fields (O:M) _ d).2.1] at b z
    unfold endOf at b z
    rw [ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_left rfl] at b z
    exact leafProper _ _ _ (.inr (.inl ⟨rfl,g,t,b,z⟩))

theorem mpChildExact {k:Nat}(p i d:PR k)(v:Fin k→M):
    eval (mpChild p i d) v=
      SmallPadding.padM (SourceLeaf.wrapMPM (GroundedMP.nextM (eval p v) (eval i v)) (eval d v))
        (NormalizedMP.Equal.targetCoeff (eval p v)) (NormalizedMP.Equal.targetTail (eval p v) (eval d v))
        (NormalizedMP.coeff (GroundedMP.nextM (eval p v) (eval i v)))
        (triple (NormalizedMP.count (GroundedMP.nextM (eval p v) (eval i v)))) :=by
  unfold mpChild
  rw [SmallPadding.padRead,wrapMPRead]
  simp only [twoE,oneE,tripleExact]
  rfl
theorem mpChildProper (p i d c:M)(h:Guard1 p d)(paid:crossBudget d≤ₚc):
    let q:=eval (mpChild (.proj 0) (.proj 1) (.proj 2)) (push p (push i (push d Fin.elim0)))
    properCore leafCheckPR q∧ordM q=rank (NormalizedMP.Equal.targetCoeff p) (NormalizedMP.Equal.targetTail p d)∧
      endM q=GroundedMP.endM (GroundedMP.nextM p i)∧
      ReceiptInfo (NormalizedMP.Equal.equalStep p d) (NormalizedMP.rankM p) (appendM (ordM q) oneOrd) c:=by
  dsimp only
  rw [mpChildExact,Equations.proj,Equations.proj,Equations.proj]
  let child:=SmallPadding.padM (SourceLeaf.wrapMPM (GroundedMP.nextM p i) d)
    (NormalizedMP.Equal.targetCoeff p) (NormalizedMP.Equal.targetTail p d)
    (NormalizedMP.coeff (GroundedMP.nextM p i)) (triple (NormalizedMP.count (GroundedMP.nextM p i)))
  change properCore leafCheckPR child∧ordM child=rank (NormalizedMP.Equal.targetCoeff p) (NormalizedMP.Equal.targetTail p d)∧endM child=GroundedMP.endM (GroundedMP.nextM p i)∧
    ReceiptInfo (NormalizedMP.Equal.equalStep p d) (NormalizedMP.rankM p) (appendM (ordM child) oneOrd) c
  have w:=wrappedMPProper p i d h
  have eq:=NormalizedMP.Equal.equalChild leafCheckPR p i d _ h.1 h.2.1 w.1 w.2.2.1 w.2.2.2
  refine ⟨eq.1,eq.2.1,eq.2.2.1.trans w.2.1,?_⟩
  have eo:ordM child=rank (NormalizedMP.Equal.targetCoeff p) (NormalizedMP.Equal.targetTail p d):=eq.2.1
  rw [eo]
  exact NormalizedMP.Equal.equalStepPaid p i d c h.1 h.2.1 paid

#print axioms wrappedMPProper
#print axioms mpChildProper
end PALogic.Spec.PA.Signed.Preproof.UnifiedSource
