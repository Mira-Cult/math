import OrdinalAnalysisAdaptersPAClockReflection436.PairedProperContract
import OrdinalAnalysisAdaptersPAClockReflection436.PairedProperRank
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Signed.PairedProper
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.PairedIdentity
open PALogic.Spec.PA.Signed.NormalizedIdentity (normalM pendingM original reply normalFields pendingFields viewM)
open PALogic.Spec.PA.Signed.Preproof (rtag rwitness properCore)
open Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem existentialWitnessCap (s i:M)(h:Valid s)(tag:rtag (ruleM s i)=lit 4):
    rwitness (ruleM s i)≤ₚcap s:=by
  rcases casesValid s h with ⟨q,hq,rfl⟩|⟨q,j,hq,t,rfl⟩
  · have stop:F (pairRule (G q) i)≠Z:=by
      intro z;rw [ruleNormal,ite_eq_left z,rtag,viewM,fstPair] at tag
      exact litNe 0 4 (by decide) tag
    rw [ruleNormal,ite_eq_right stop,rtag,viewM,fstPair] at tag
    obtain ⟨ph,_⟩:=existentialPhase q i hq.1 tag
    rw [ruleNormal,ite_eq_right stop,rwitness,viewM,sndPair,sndPair,fstPair,pairWitnessRead,ph,ite_eq_right (show (O:M)≠Z from Equations.nz _)]
    have b:=(capBounds (normalM q) (cap (normalM q))).mp (leR _)
    rw [(normalFields q).2.1] at b
    exact b.2.1
  · rw [rulePending,rtag,viewM,fstPair] at tag;exact False.elim (litNe 2 4 (by decide) tag)

theorem resourceSuccessor (leaf : PR 1)(s i:M)(h:Valid s)(kind:nextKind s i=O):
    properCore leaf (nextPayload s i)∧Preproof.ordM (nextPayload s i)=rank Z (childTail s i)∧
    Preproof.endM (nextPayload s i)=nextEnd s i ∧ Preproof.cutM (nextPayload s i)=Z∧Preproof.accM (nextPayload s i)=Z:=by
  rcases casesValid s h with ⟨q,hq,rfl⟩|⟨q,j,hq,t,rfl⟩
  · rw [nextEndExact,ite_eq_left kind,childTailExact,ite_eq_left kind,nextPayloadNormal,ite_eq_left kind]
    let n:=pairWitness (G q) i
    have f:=ResourceIdentity.resourceLeafFields n
    have p:properCore leaf (ResourceIdentity.resourceLeaf n):=Preproof.properResourceIntro leaf n _ Z ResourceIdentity.resourceRankValid ResourceIdentity.resourceRankLarge (.inl rfl)
    exact ⟨p,f.2.2.1.trans ResourceIdentity.resourceRankExact,rfl,f.2.2.2.1,f.2.2.2.2.1⟩
  · rw [nextKindPending] at kind;exact False.elim (Equations.nz _ kind.symm)

#print axioms existentialWitnessCap
#print axioms resourceSuccessor
end PALogic.Spec.PA.Signed.PairedProper
