import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceMPCap
import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceGen
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceMPDispatch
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

theorem mpRawCap (p i d N:M)(h:UnifiedSource.Guard1 p d)
    (old:coreCap leafCapPR (UnifiedSource.leafM O p d)≤ₚN):
    coreCap leafCapPR (SourceLeaf.wrapMPM (GroundedMP.nextM p i) d)≤ₚN:=by
  let q:=GroundedMP.nextM p i
  have cap:=(oldCap1 p d N).mp old
  have e:=UnifiedSource.wrappedMPProper p i d h
  dsimp only at e
  have endBound:resourceBound (GroundedMP.endM q)≤ₚN:=by rw [mpResourceNext p i d h];exact cap.2.2.1
  rw [SourceLeaf.wrapMPExact]
  by_cases t3:MP.modeM q=lit 3
  · rw [ite_eq_left t3,←UnifiedSource.oldLeaf _ _ _ (.inl rfl)]
    have ee:=e.2.1
    rw [SourceLeaf.wrapMPExact,ite_eq_left t3,←UnifiedSource.oldLeaf _ _ _ (.inl rfl),UnifiedSource.frameEnd] at ee
    exact (oldCap0 _ _ _).mpr ⟨cap.1,cap.2.1,ee.symm ▸ endBound,
      by rw [mpEnvNext p i d h (fun eq=>nL 3 4 (by decide) (t3.symm.trans eq))];exact cap.2.2.2⟩
  · rw [ite_eq_right t3]
    by_cases t4:MP.modeM q=lit 4
    · rw [ite_eq_left t4,←UnifiedSource.oldLeaf _ _ _ (.inr (.inr rfl))]
      have ee:=e.2.1
      rw [SourceLeaf.wrapMPExact,ite_eq_right t3,ite_eq_left t4,←UnifiedSource.oldLeaf _ _ _ (.inr (.inr rfl)),(UnifiedSource.fields (lit 2) _ _).2.1] at ee
      unfold UnifiedSource.endOf at ee
      rw [ite_eq_right (show (lit 2:M)≠Z from Equations.nz _),ite_eq_right (show (lit 2:M)≠O from nL 2 1 (by decide)),ite_eq_left rfl] at ee
      exact (oldCap2 _ _ _).mpr ⟨cap.1,cap.2.1,ee.symm ▸ endBound,by rw [mpNormalCap p i d h t4];exact endBound⟩
    · rw [ite_eq_right t4,←UnifiedSource.oldLeaf _ _ _ (.inr (.inl rfl))]
      exact (oldCap1 _ _ _).mpr ⟨cap.1,cap.2.1,endBound,by rw [mpEnvNext p i d h t4];exact cap.2.2.2⟩

theorem mpSelectedCap (p i d N:M)(h:UnifiedSource.Guard1 p d)
    (old:coreCap leafCapPR (UnifiedSource.leafM O p d)≤ₚN):
    coreCap leafCapPR (mpSelected p i d)≤ₚN:=by
  rw [mpSelectedExact]
  have e:=UnifiedSource.mpChildProper p i d (crossBudget d) h (leR _)
  dsimp only at e
  rw [UnifiedSource.mpChildExact,Equations.proj,Equations.proj,Equations.proj] at e
  exact SmallPadding.padCap leafCheckPR leafCapPR _ _ _ _ _ N (oldCore _ e.1) (mpRawCap p i d N h old)

#print axioms mpSelectedCap
end PALogic.Spec.PA.Signed.Preproof.FullSource
