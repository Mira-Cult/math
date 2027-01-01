import OrdinalAnalysisAdaptersPAClockReflection436.PairedPrefixLocal
import OrdinalAnalysisAdaptersPAClockReflection436.PairedPrefixNext
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
namespace PALogic.Spec.PA.Signed.PairedPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.PairedIdentity
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Signed.NormalizedIdentity (normalM normalFields viewM)
open PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix (rawL rawR leftImp rightImp)
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem ln (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem capBounds (s C:M):cap s≤ₚC↔resourceBound (endM s)≤ₚC∧SourceLeaf.envMax (MP.envM (frame s))≤ₚC∧
    (if tag (frame s)=lit 7 then witness (frame s) else Z)≤ₚC:=by rw [capExact,normMaxLe,normMaxLe]

theorem branchNonAbsence (s i d:M)(h:Valid s d)(live:F (ruleM s i)≠Z):F (rbranch (ruleM s i))≠lit 3:=by
  rcases prefixCases s d h with ⟨ht,t|t|t⟩|⟨ht,t|t|t|t|⟨t,z⟩⟩
  · rw [ruleExact,ruleAt,t,ite_eq_left rfl,rbranch,viewM,sndPair,sndPair,sndPair,rawNeg,fstPair];exact ln 1 3 (by decide)
  · rw [ruleExact,ruleAt,t,ite_eq_right (show (O:M)≠Z from ln 1 0 (by decide)),ite_eq_left rfl,rbranch,viewM,sndPair,sndPair,sndPair,rawPos,fstPair];exact ln 0 3 (by decide)
  · rw [ruleExact,ruleAt,t,ite_eq_right (show (lit 2:M)≠Z from ln 2 0 (by decide)),ite_eq_right (show (lit 2:M)≠O from ln 2 1 (by decide)),ite_eq_left rfl,ite_eq_left ht,rbranch,viewM,sndPair,sndPair,sndPair]
    by_cases z:i=Z
    · rw [ite_eq_left z,fstPair];exact ln 2 3 (by decide)
    · rw [ite_eq_right z,root7 _ h.1 ht,leftImp,viewLeft,principalAllNeg,pv,sndPair,fstPair,rawNeg,fstPair];exact ln 1 3 (by decide)
  · rw [ruleExact,ruleAt,t,ite_eq_left rfl,rbranch,viewM,sndPair,sndPair,sndPair,rawNeg,fstPair];exact ln 1 3 (by decide)
  · rw [ruleExact,ruleAt,t,ite_eq_right (show (O:M)≠Z from ln 1 0 (by decide)),ite_eq_left rfl,rbranch,viewM,sndPair,sndPair,sndPair,rawPos,fstPair];exact ln 0 3 (by decide)
  · rw [ruleExact,ruleAt,t,ite_eq_right (show (lit 2:M)≠Z from ln 2 0 (by decide)),ite_eq_right (show (lit 2:M)≠O from ln 2 1 (by decide)),ite_eq_left rfl,ite_eq_right (by rw [ht];exact ln 9 7 (by decide)),rbranch,viewM,sndPair,sndPair,sndPair,rawNeg,fstPair];exact ln 1 3 (by decide)
  · rw [ruleExact,ruleAt,t,ite_eq_right (show (lit 3:M)≠Z from ln 3 0 (by decide)),ite_eq_right (show (lit 3:M)≠O from ln 3 1 (by decide)),ite_eq_right (ln 3 2 (by decide)),ite_eq_left rfl,rbranch,viewM,sndPair,sndPair,sndPair,rawPos,fstPair];exact ln 0 3 (by decide)
  · rw [ruleExact,ruleAt,t,ite_eq_right (show (lit 4:M)≠Z from ln 4 0 (by decide)),ite_eq_right (show (lit 4:M)≠O from ln 4 1 (by decide)),ite_eq_right (ln 4 2 (by decide)),ite_eq_right (ln 4 3 (by decide)),ite_eq_left rfl,viewM,fstPair] at live
    exact False.elim (live rfl)

theorem stepLocal (s i d:M)(h:Valid s d)(live:F (ruleM s i)≠Z):
    member (rprincipal (ruleM s i)) (endM s)∧unaryIntro (rbranch (ruleM s i)) (endM s) (nextEnd s i):=by
  rcases prefixCases s d h with ⟨ht,t|t|t⟩|⟨ht,t|t|t|t|⟨t,z⟩⟩
  · exact phase0Local _ _ t
  · exact phase1Local _ _ _ h t
  · exact phase2SevenLocal _ _ _ h t ht
  · exact phase0Local _ _ t
  · exact phase1Local _ _ _ h t
  · exact phase2NineLocal _ _ _ h t ht
  · exact phase3Local _ _ _ h t ht
  · rw [ruleExact,ruleAt,t,ite_eq_right (show (lit 4:M)≠Z from ln 4 0 (by decide)),ite_eq_right (show (lit 4:M)≠O from ln 4 1 (by decide)),ite_eq_right (ln 4 2 (by decide)),ite_eq_right (ln 4 3 (by decide)),ite_eq_left rfl,viewM,fstPair] at live
    exact False.elim (live rfl)

theorem nextEndCap (s i d C:M)(h:Valid s d)(live:F (ruleM s i)≠Z)(hc:cap s≤ₚC):
    resourceBound (nextEnd s i)≤ₚC :=
  leTrans (Preproof.resourceOrdinaryBranch _ _ _ (branchNonAbsence s i d h live) (stepLocal s i d h live).2) ((capBounds s C).mp hc).1

theorem nextPrefixCap (s i d C:M)(h:Valid s d)(live:F (ruleM s i)≠Z)(hc:cap s≤ₚC)(kind:nextKind s i=Z):
    cap (nextPayload s i)≤ₚC:=by
  have b:=(capBounds s C).mp hc
  have e:=nextEndCap s i d C h live hc
  rw [nextEndExact,ite_eq_left kind] at e
  apply (capBounds _ _).mpr
  refine ⟨e,?_⟩
  rw [prefixPayload _ _ kind,(mkFields _ _).2]
  exact b.2

theorem nextPairCap (s i d C:M)(h:Valid s d)(live:F (ruleM s i)≠Z)(hc:cap s≤ₚC)(kind:nextKind s i=O):
    PairedProper.cap (nextPayload s i)≤ₚC:=by
  have e:=nextEndCap s i d C h live hc
  rw [nextEndExact,ite_eq_right (by rw [kind];exact ln 1 0 (by decide)),ite_eq_left kind] at e
  apply (PairedProper.capBounds _ _).mpr
  refine ⟨e,?_⟩
  rw [pairedPayload _ _ kind,(normalFields _).2.1,(normalFields _).2.2]
  refine ⟨?_,leZ _⟩
  by_cases t:tag (frame s)=lit 7
  · rw [ite_eq_left t,pair7RawFields,(pairNodeFields ..).2.2.2.2]
    exact leZ _
  · rw [ite_eq_right t]
    have eq:at2 termEvalPR (term1 (frame s)) (MP.envM (frame s))=at2 termEvalPR (term2 (frame s)) (MP.envM (frame s)):=by
      by_contra ne
      have k:F (eq9M (frame s))=Z:=by rw [eq9Raw,ite_eq_right ne,fstPair]
      rw [nextKindExact,kindAt] at kind
      by_cases n:stage s=lit 2
      · rw [ite_eq_left n,ite_eq_right t] at kind;exact ln 0 1 (by decide) kind
      · rw [ite_eq_right n,k] at kind
        by_cases th:stage s=lit 3
        · rw [ite_eq_left th,ite_eq_left rfl] at kind;exact ln 0 1 (by decide) kind
        · rw [ite_eq_right th] at kind;exact ln 0 1 (by decide) kind
    rw [eq9Raw,ite_eq_left eq,sndPair,sndPair,(pairNodeFields ..).2.2.2.2]
    exact leZ _

theorem resourceCap (leaf capLeaf:PR 1)(s i C:M)(hc:cap s≤ₚC)(kind:nextKind s i=lit 2):
    coreCap capLeaf (nextPayload s i)≤ₚC:=by
  have b:=(capBounds s C).mp hc
  have one:O≤ₚC:=leTrans (resourcePositive _) b.1
  have ht:=resourceKindTag s i kind
  have n:=b.2.2
  rw [ite_eq_left ht] at n
  rw [resourcePayload _ _ kind]
  exact resourceReachCap capLeaf leaf _ _ _ ResourceIdentity.resourceRankValid ResourceIdentity.resourceRankLarge one n

#print axioms nextEndCap
#print axioms nextPrefixCap
#print axioms nextPairCap
#print axioms resourceCap
end PALogic.Spec.PA.Signed.PairedPrefix
