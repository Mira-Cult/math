import OrdinalAnalysisAdaptersPAClockReflection436.ProperSourceLeaf
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof.SourceLeaf
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]

noncomputable def endOf (t s:M):M:=if t=Z then GroundedMP.frameEnd s else if t=O then GroundedMP.endM s else NormalizedIdentity.endM s
noncomputable def ordOf (t s:M):M:=if t=Z then at1 frameRankPR s else if t=O then NormalizedMP.rankM s else NormalizedIdentity.rankM s
noncomputable def cutOf (t d:M):M:=if t=lit 2 then Z else syntaxBudget d

theorem leafNodeFields (t s d:M):leafM t s d=nodeM (lit 7) (endOf t s) (ordOf t s) (cutOf t d) Z (pairN t s) d Z Z := by
  unfold leafM leafPR leafNode at3 leafEnd leafRank leafCut
  simp only [nodeExact,constE,chooseE,eqIfE',oneE,Equations.proj,Equations.zero,pairE,syntaxBudgetExact]
  change nodeM (lit 7) (cond t (GroundedMP.frameEnd s) (if t=O then GroundedMP.endM s else NormalizedIdentity.endM s))
    (cond t (at1 frameRankPR s) (if t=O then NormalizedMP.rankM s else NormalizedIdentity.rankM s))
    (cutOf t d) Z (pairN t s) d Z Z=_
  unfold endOf ordOf
  by_cases z:t=Z
  · rw [z,condZ,condZ,ite_eq_left rfl,ite_eq_left rfl]
  · rw [condNZ z,condNZ z,ite_eq_right z,ite_eq_right z]

theorem leafFields (t s d:M):
    let p:=leafM t s d
    at1 tag p=lit 7∧endM p=endOf t s∧ordM p=ordOf t s∧cutM p=cutOf t d∧accM p=Z∧
    familyM p=t∧stateM p=s∧budgetM p=d := by
  dsimp only
  rw [leafNodeFields]
  obtain ⟨ht,he,ho,hc,ha,hd,hu,_,_⟩:=nodeFields (lit 7:M) (endOf t s) (ordOf t s) (cutOf t d) Z (pairN t s) d Z Z
  refine ⟨ht,he,ho,hc,ha,?_,?_,hu⟩
  · unfold familyM familyP at1
    rw [oneE,fE];change F (at1 dataP (nodeM (lit 7) (endOf t s) (ordOf t s) (cutOf t d) Z (pairN t s) d Z Z))=t
    rw [hd,fstPair]
  · unfold stateM stateP at1
    rw [oneE,gE];change G (at1 dataP (nodeM (lit 7) (endOf t s) (ordOf t s) (cutOf t d) Z (pairN t s) d Z Z))=s
    rw [hd,sndPair]

theorem leafAdmitted (t s d:M)(h:FamilyGuard t s d):at1 leafCheckPR (leafM t s d)=O := by
  apply (leafCheckExact _).mpr
  obtain ⟨_,_,_,_,_,ht,hs,hd⟩:=leafFields t s d
  rw [ht,hs,hd];exact ⟨rfl,h⟩

theorem frameRankExact (s:M):at1 frameRankPR s=scaledRank (S (MP.twice (F (MP.proofM s)))) Z := by
  unfold frameRankPR at1
  rw [oneE,pairE,constE,Equations.proj]
  change NormalizedMP.rankM (pairN (lit 3) s)=_
  rw [NormalizedMP.rankExact,NormalizedMP.coeff3,NormalizedMP.countSource _ _ (fun e=>by have h:=litInjective 3 2 e;contradiction) (fun e=>by have h:=litInjective 3 4 e;contradiction)]

#print axioms leafFields
#print axioms leafAdmitted
#print axioms frameRankExact
end PALogic.Spec.PA.Signed.Preproof.SourceLeaf
