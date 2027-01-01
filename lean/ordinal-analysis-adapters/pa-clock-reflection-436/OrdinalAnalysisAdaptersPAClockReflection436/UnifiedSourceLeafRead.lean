import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceLeafCode
import OrdinalAnalysisAdaptersPAClockReflection436.SourceLeafProper
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace PALogic.Spec.PA.Signed.Preproof.UnifiedSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.Induction
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]

private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)
theorem switchRead {k:Nat}(t:PR k)(rows:List (Nat×PR k))(z:PR k)(v:Fin k→M):
    eval (switch t rows z) v=
      if let some p:=rows.find? (fun q=>eval t v=lit q.1) then eval p.2 v else eval z v :=by
  induction rows with
  | nil=>rfl
  | cons q qs ih=>
    rw [switch,eqIfE',constE]
    unfold List.find?
    by_cases h:eval t v=lit q.1
    · rw [ite_eq_left h];simp [h]
    · rw [ite_eq_right h,ih];simp [h]

noncomputable def endOf (t s:M):M:=
  if t=Z then GroundedMP.frameEnd s else if t=O then GroundedMP.endM s else
    if t=lit 2 then NormalizedIdentity.endM s else if t=lit 3 then ProperPrefix.endM s else if t=lit 4 then Induction.endM s else Z
noncomputable def ordOf (t s:M):M:=
  if t=Z then at1 SourceLeaf.frameRankPR s else if t=O then NormalizedMP.rankM s else
    if t=lit 2 then NormalizedIdentity.rankM s else if t=lit 3 then ProperPrefix.rankM s else if t=lit 4 then ResourceRank.rankM s else Z
noncomputable def cutOf (t d:M):M:=if t=lit 2 then Z else syntaxBudget d

theorem endRead {k:Nat}(t s:PR k)(v:Fin k→M):eval (endCode t s) v=endOf (eval t v) (eval s v):=by
  unfold endCode switch endOf
  simp only [switch,eqIfE',constE,oneE,Equations.zero] <;> rfl
theorem rankRead {k:Nat}(t s:PR k)(v:Fin k→M):eval (rankCode t s) v=ordOf (eval t v) (eval s v):=by
  unfold rankCode switch ordOf
  simp only [switch,eqIfE',constE,oneE,Equations.zero] <;> rfl
theorem cutRead {k:Nat}(t d:PR k)(v:Fin k→M):eval (cutCode t d) v=cutOf (eval t v) (eval d v):=by
  unfold cutCode cutOf
  rw [eqIfE',constE,Equations.zero,syntaxBudgetExact]

theorem leafNodeRead {k:Nat}(t s d:PR k)(v:Fin k→M):
    eval (leafNode t s d) v=nodeM (lit 7) (endOf (eval t v) (eval s v))
      (ordOf (eval t v) (eval s v)) (cutOf (eval t v) (eval d v)) Z (pairN (eval t v) (eval s v)) (eval d v) Z Z:=by
  unfold leafNode
  simp only [nodeExact,constE,endRead,rankRead,cutRead,Equations.zero,pairE]

theorem leafRead (t s d:M):leafM t s d=nodeM (lit 7) (endOf t s) (ordOf t s) (cutOf t d) Z (pairN t s) d Z Z:=by
  unfold leafM leafPR at3
  rw [leafNodeRead,Equations.proj,Equations.proj,Equations.proj]
  rfl

theorem fields (t s d:M):
    let p:=leafM t s d
    at1 tag p=lit 7∧endM p=endOf t s∧ordM p=ordOf t s∧cutM p=cutOf t d∧accM p=Z∧
    SourceLeaf.familyM p=t∧SourceLeaf.stateM p=s∧SourceLeaf.budgetM p=d :=by
  dsimp only
  rw [leafRead]
  obtain ⟨ht,he,ho,hc,ha,hd,hu,_,_⟩:=nodeFields (lit 7:M) (endOf t s) (ordOf t s) (cutOf t d) Z (pairN t s) d Z Z
  refine ⟨ht,he,ho,hc,ha,?_,?_,hu⟩
  · unfold SourceLeaf.familyM SourceLeaf.familyP at1;rw [oneE,fE]
    change F (at1 dataP (nodeM (lit 7) (endOf t s) (ordOf t s) (cutOf t d) Z (pairN t s) d Z Z))=t
    rw [hd,fstPair]
  · unfold SourceLeaf.stateM SourceLeaf.stateP at1;rw [oneE,gE]
    change G (at1 dataP (nodeM (lit 7) (endOf t s) (ordOf t s) (cutOf t d) Z (pairN t s) d Z Z))=s
    rw [hd,sndPair]

theorem andBitRead {k:Nat}(a b:PR k)(v:Fin k→M):eval (andBit a b) v=O↔eval a v=O∧eval b v=O:=by
  unfold andBit
  rw [eqIfE',constE]
  change (if eval a v=O then _ else _)=(O:M)↔_
  by_cases h:eval a v=O
  · rw [ite_eq_left h];simp [h]
  · rw [ite_eq_right h,Equations.zero];simp [h,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]

theorem fixedMarkersRead {k:Nat}(d w:PR k)(v:Fin k→M):eval (fixedMarkers d w) v=O↔
    member (pairN (lit 3) (crossBudget (eval d v))) (eval w v)∧member (pairN (lit 3) Z) (eval w v):=by
  unfold fixedMarkers
  rw [andBitRead,SourceLeaf.markerExact,SourceLeaf.markerExact,crossBudgetExact,Equations.zero]

def Guard0 (s d:M):Prop:=
  VProof (MP.proofM s) (MP.formM s)∧G (MP.proofM s)≤ₚd∧
  member (pairN (lit 3) (crossBudget d)) (GroundedMP.frameEnd s)∧member (pairN (lit 3) Z) (GroundedMP.frameEnd s)
def Guard1 (s d:M):Prop:=
  NormalizedMP.Guard s d∧MP.modeM s<ₚlit 3∧
  member (pairN (lit 3) (crossBudget d)) (GroundedMP.endM s)∧member (pairN (lit 3) Z) (GroundedMP.endM s)
def Guard3 (s d:M):Prop:=
  VProof (MP.proofM (ProperPrefix.frame s)) (MP.formM (ProperPrefix.frame s))∧
  G (MP.proofM (ProperPrefix.frame s))≤ₚd∧F (G (MP.proofM (ProperPrefix.frame s)))=lit 18∧
  Z<ₚProperPrefix.stage s∧ProperPrefix.stage s<ₚlit 5∧
  member (pairN (lit 3) (crossBudget d)) (ProperPrefix.endM s)∧member (pairN (lit 3) Z) (ProperPrefix.endM s)
def Guard (t s d:M):Prop:=
  (t=Z∧Guard0 s d)∨(t=O∧Guard1 s d)∨(t=lit 2∧ResourceIdentity.Valid s)∨
    (t=lit 3∧Guard3 s d)∨(t=lit 4∧ProperLoop.SourceGuard s d)

theorem guard0Read {k:Nat}(s d:PR k)(v:Fin k→M):
    eval (andBit (two SourceLeaf.frameGuard s d) (fixedMarkers d (one GroundedMP.frameEndPR s))) v=O↔Guard0 (eval s v) (eval d v):=by
  unfold Guard0
  rw [andBitRead,twoE,SourceLeaf.frameGuardExact,fixedMarkersRead,oneE]
  change ((_∧_)∧_∧_)↔_∧_∧_∧_
  exact ⟨fun h=>⟨h.1.1,h.1.2,h.2⟩,fun h=>⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩
theorem guard1Read {k:Nat}(s d:PR k)(v:Fin k→M):
    eval (andBit (two NormalizedMP.guardPR s d)
      (ltIf (one MP.modeP s) (constant 3) (fixedMarkers d (one GroundedMP.endPR s)) .zero)) v=O↔Guard1 (eval s v) (eval d v):=by
  unfold Guard1
  rw [andBitRead,twoE,NormalizedMP.guardExact]
  by_cases h:MP.modeM (eval s v)<ₚlit 3
  · rw [ltIfYes _ _ _ _ _ (show eval (one MP.modeP s) v<ₚeval (constant 3) v by rw [oneE,constE];exact h),fixedMarkersRead,oneE]
    exact ⟨fun z=>⟨z.1,h,z.2⟩,fun z=>⟨z.1,z.2.2⟩⟩
  · rw [ltIfNo _ _ _ _ _ (show eval (constant 3) v≤ₚeval (one MP.modeP s) v by rw [oneE,constE];exact (leOrLt _ _).resolve_right h),Equations.zero]
    exact ⟨fun z=>False.elim (Equations.nz _ z.2.symm),fun z=>False.elim (h z.2.1)⟩

end PALogic.Spec.PA.Signed.Preproof.UnifiedSource
