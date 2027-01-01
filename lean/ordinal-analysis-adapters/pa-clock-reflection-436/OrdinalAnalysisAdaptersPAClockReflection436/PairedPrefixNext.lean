import OrdinalAnalysisAdaptersPAClockReflection436.PairedPrefixTransitions
import OrdinalAnalysisAdaptersPAClockReflection436.ResourceReachCap
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
namespace PALogic.Spec.PA.Signed.PairedPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed
open PALogic.Spec.PA.Signed.NormalizedIdentity (normalM viewM)
open PALogic.Spec.PA.Signed.Preproof
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem ln (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem nextKindCases (s i:M):nextKind s i=Z∨nextKind s i=O∨nextKind s i=lit 2:=by
  rw [nextKindExact,kindAt]
  split
  · split
    · split
      · exact .inr (.inr rfl)
      · exact .inr (.inl rfl)
    · exact .inl rfl
  · split
    · split
      · exact .inl rfl
      · exact .inr (.inl rfl)
    · exact .inl rfl

theorem nextPrefixValid (s i d:M)(h:Valid s d)(live:F (ruleM s i)≠Z)(k:nextKind s i=Z):Valid (nextPayload s i) d:=by
  rw [prefixPayload _ _ k]
  apply validMk _ _ _ h
  rcases prefixCases s d h with ⟨ht,t|t|t⟩|⟨ht,t|t|t|t|⟨t,z⟩⟩
  · exact .inl ⟨ht,by rw [t];exact leSucc (leStep _)⟩
  · exact .inl ⟨ht,by rw [t];exact leR _⟩
  · rw [nextKindExact,kindAt,t,ite_eq_left rfl,ite_eq_left ht] at k
    by_cases z:i=Z
    · rw [ite_eq_left z] at k;exact False.elim (ln 2 0 (by decide) k)
    · rw [ite_eq_right z] at k;exact False.elim (ln 1 0 (by decide) k)
  · exact .inr ⟨ht,.inl (by rw [t];exact leSucc (leSucc (leZ _)))⟩
  · exact .inr ⟨ht,.inl (by rw [t];exact leStep _)⟩
  · exact .inr ⟨ht,.inl (by rw [t];exact leR _)⟩
  · rw [nextKindExact,kindAt,t,ite_eq_right (ln 3 2 (by decide)),ite_eq_left rfl] at k
    by_cases z:F (eq9M (frame s))=Z
    · exact .inr ⟨ht,.inr ⟨by rw [t];rfl,z⟩⟩
    · rw [ite_eq_right z] at k;exact False.elim (ln 1 0 (by decide) k)
  · rw [ruleExact,ruleAt,t,ite_eq_right (show (lit 4:M)≠Z from ln 4 0 (by decide)),ite_eq_right (show (lit 4:M)≠O from ln 4 1 (by decide)),ite_eq_right (ln 4 2 (by decide)),ite_eq_right (ln 4 3 (by decide)),ite_eq_left rfl,viewM,fstPair] at live
    exact False.elim (live rfl)

theorem nextPairValid (s i d:M)(h:Valid s d)(k:nextKind s i=O):PairedProper.Valid (nextPayload s i):=by
  rw [pairedPayload _ _ k]
  by_cases t:tag (frame s)=lit 7
  · rw [ite_eq_left t];exact (pair7Target _ h.1 t).1
  · rw [ite_eq_right t]
    have ht:tag (frame s)=lit 9:=h.2.2.1.elim (fun z=>False.elim (t z.1)) (fun z=>z.1)
    have z:F (eq9M (frame s))≠Z:=by
      intro z
      rw [nextKindExact,kindAt,ite_eq_right t] at k
      by_cases two:stage s=lit 2
      · rw [ite_eq_left two] at k;exact ln 0 1 (by decide) k
      · rw [ite_eq_right two,z] at k
        by_cases th:stage s=lit 3
        · rw [ite_eq_left th,ite_eq_left rfl] at k;exact ln 0 1 (by decide) k
        · rw [ite_eq_right th] at k;exact ln 0 1 (by decide) k
    rcases eq9State _ h.1 ht with a|a
    · exact (eq9Target _ h.1 ht a.1).1
    · exact False.elim (z a.1)

theorem resourceKindTag (s i:M)(k:nextKind s i=lit 2):tag (frame s)=lit 7:=by
  rw [nextKindExact,kindAt] at k
  by_cases t:stage s=lit 2
  · rw [ite_eq_left t] at k
    by_contra ne;rw [ite_eq_right ne] at k;exact ln 0 2 (by decide) k
  · rw [ite_eq_right t] at k
    by_cases q:stage s=lit 3
    · rw [ite_eq_left q] at k
      split at k
      · exact False.elim (ln 0 2 (by decide) k)
      · exact False.elim (ln 1 2 (by decide) k)
    · rw [ite_eq_right q] at k;exact False.elim (ln 0 2 (by decide) k)

theorem resourceSuccessor (leaf:PR 1)(s i:M)(kind:nextKind s i=lit 2):
    properCore leaf (nextPayload s i)∧Preproof.ordM (nextPayload s i)=rank Z (childTail s i)∧
    Preproof.endM (nextPayload s i)=nextEnd s i∧Preproof.cutM (nextPayload s i)=Z∧Preproof.accM (nextPayload s i)=Z:=by
  rw [nextEndExact,ite_eq_right (by rw [kind];exact ln 2 0 (by decide)),ite_eq_right (by rw [kind];exact ln 2 1 (by decide)),ite_eq_left kind,childTailExact,ite_eq_right (by rw [kind];exact ln 2 0 (by decide)),ite_eq_right (by rw [kind];exact ln 2 1 (by decide)),ite_eq_left kind,resourcePayload _ _ kind]
  have p:=resourceReachProper leaf (witness (frame s)) (Identity.finiteOrdinal (lit 2)) ResourceIdentity.resourceRankValid ResourceIdentity.resourceRankLarge
  refine ⟨p.1,?_,rfl,p.2.1,p.2.2⟩
  rw [Identity.finiteOrdinalExact,show (lit 2:M)=S (S Z) from rfl,copiesSucc,copiesSucc,copiesZero,resourceReachFinite,rankZero]

#print axioms nextPrefixValid
#print axioms nextPairValid
#print axioms resourceSuccessor
end PALogic.Spec.PA.Signed.PairedPrefix
