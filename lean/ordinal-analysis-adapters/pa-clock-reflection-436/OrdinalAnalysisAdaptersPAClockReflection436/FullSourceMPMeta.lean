import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceCapRead
import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceMP
import OrdinalAnalysisAdaptersPAClockReflection436.SourcePaddingCap
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.FullSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem oldCap0 (s d N:M):
    coreCap leafCapPR (UnifiedSource.leafM Z s d)≤ₚN↔MacroPrefix.crossBudget d≤ₚN∧crossBudget d≤ₚN∧
      resourceBound (GroundedMP.frameEnd s)≤ₚN∧SourceLeaf.envMax (MP.envM s)≤ₚN:=by
  apply Iff.trans (oldCoreCapBound Z s d N _ _)
  · unfold UnifiedSource.endOf UnifiedSource.ownCap;rw [ite_eq_left rfl,ite_eq_left rfl]
  · intro m;cases m <;> first | exact nL 0 5 (by decide) | exact nL 0 6 (by decide) | exact nL 0 7 (by decide) | exact nL 0 8 (by decide) | exact nL 0 9 (by decide)
  · exact nL 0 10 (by decide)

theorem oldCap1 (s d N:M):
    coreCap leafCapPR (UnifiedSource.leafM O s d)≤ₚN↔MacroPrefix.crossBudget d≤ₚN∧crossBudget d≤ₚN∧
      resourceBound (GroundedMP.endM s)≤ₚN∧SourceLeaf.envMax (MP.envM (MP.payloadM s))≤ₚN:=by
  apply Iff.trans (oldCoreCapBound O s d N _ _)
  · unfold UnifiedSource.endOf UnifiedSource.ownCap
    rw [ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_left rfl,ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_left rfl]
  · intro m;cases m <;> first | exact nL 1 5 (by decide) | exact nL 1 6 (by decide) | exact nL 1 7 (by decide) | exact nL 1 8 (by decide) | exact nL 1 9 (by decide)
  · exact nL 1 10 (by decide)

theorem oldCap2 (s d N:M):
    coreCap leafCapPR (UnifiedSource.leafM (lit 2) s d)≤ₚN↔MacroPrefix.crossBudget d≤ₚN∧crossBudget d≤ₚN∧
      resourceBound (NormalizedIdentity.endM s)≤ₚN∧ResourceIdentity.cap s≤ₚN:=by
  apply Iff.trans (oldCoreCapBound (lit 2) s d N _ _)
  · unfold UnifiedSource.endOf UnifiedSource.ownCap
    simp [show (lit 2:M)≠Z from Equations.nz _,show (lit 2:M)≠O from nL 2 1 (by decide)]
  · intro m;cases m <;> first | exact nL 2 5 (by decide) | exact nL 2 6 (by decide) | exact nL 2 7 (by decide) | exact nL 2 8 (by decide) | exact nL 2 9 (by decide)
  · exact nL 2 10 (by decide)

theorem wrappedMPMeta (q d:M):
    cutM (SourceLeaf.wrapMPM q d)≤ₚsyntaxBudget d∧accM (SourceLeaf.wrapMPM q d)=Z:=by
  rw [SourceLeaf.wrapMPExact]
  by_cases t3:MP.modeM q=lit 3
  · rw [ite_eq_left t3,←UnifiedSource.oldLeaf _ _ _ (.inl rfl)]
    obtain ⟨_,_,_,hc,ha,_,_,_⟩:=UnifiedSource.fields Z (MP.payloadM q) d
    rw [hc,ha];unfold UnifiedSource.cutOf;rw [ite_eq_right (show (Z:M)≠lit 2 from nL 0 2 (by decide))]
    exact ⟨leR _,rfl⟩
  · rw [ite_eq_right t3]
    by_cases t4:MP.modeM q=lit 4
    · rw [ite_eq_left t4,←UnifiedSource.oldLeaf _ _ _ (.inr (.inr rfl))]
      obtain ⟨_,_,_,hc,ha,_,_,_⟩:=UnifiedSource.fields (lit 2) (NormalizedIdentity.normalM (MP.payloadM q)) d
      rw [hc,ha];unfold UnifiedSource.cutOf;rw [ite_eq_left rfl];exact ⟨leZ _,rfl⟩
    · rw [ite_eq_right t4,←UnifiedSource.oldLeaf _ _ _ (.inr (.inl rfl))]
      obtain ⟨_,_,_,hc,ha,_,_,_⟩:=UnifiedSource.fields O q d
      rw [hc,ha];unfold UnifiedSource.cutOf;rw [ite_eq_right (show (O:M)≠lit 2 from nL 1 2 (by decide))];exact ⟨leR _,rfl⟩

theorem mpChildMeta (p i d:M)(h:UnifiedSource.Guard1 p d):
    let q:=SmallPadding.padM (SourceLeaf.wrapMPM (GroundedMP.nextM p i) d)
      (NormalizedMP.Equal.targetCoeff p) (NormalizedMP.Equal.targetTail p d)
      (NormalizedMP.coeff (GroundedMP.nextM p i)) (triple (NormalizedMP.count (GroundedMP.nextM p i)))
    cutM q≤ₚsyntaxBudget d∧accM q=Z:=by
  dsimp only
  have w:=UnifiedSource.wrappedMPProper p i d h
  have eq:=NormalizedMP.Equal.equalChild UnifiedSource.leafCheckPR p i d _ h.1 h.2.1 w.1 w.2.2.1 w.2.2.2
  rw [eq.2.2.2.1,eq.2.2.2.2]
  exact wrappedMPMeta _ d
#print axioms mpChildMeta
end PALogic.Spec.PA.Signed.Preproof.FullSource
