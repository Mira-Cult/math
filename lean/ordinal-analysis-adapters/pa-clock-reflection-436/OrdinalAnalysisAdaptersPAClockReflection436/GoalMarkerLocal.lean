import OrdinalAnalysisAdaptersPAClockReflection436.GoalMarkerStep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open PALogic.Spec.PA.Signed.Preproof (power3)
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective _ _ e)
private theorem tagLt (a:Nat)(h:a<4):(lit a:M)<ₚlit 4:=by
  have aux (a b:Nat)(h:a≤b):(lit a:M)≤ₚlit b:=by
    induction h with
    |refl=>exact leR _
    |step _ ih=>exact leTrans ih (leStep _)
  exact aux (a+1) 4 h

theorem kindEntry0 (f n z:M):at1 goalMarkKindPR (entryMark 0 f n z)=lit 3:=by
  rw [kindDispatch];unfold entryMark;rw [fstPair,ite_eq_left rfl]
theorem choiceEntry0 (f n z:M):at1 goalMarkChoicePR (entryMark 0 f n z)=n:=by
  rw [choiceDispatch];unfold entryMark;rw [fstPair,sndPair,ite_eq_left rfl,(entryFields f n z).2.1]
theorem kindGraphMark (g:M):at1 goalMarkKindPR (graphMark g)=at1 (markKindPR goalRows) g:=by
  rw [kindDispatch];unfold graphMark
  rw [fstPair,sndPair,ite_eq_right (litNe 4 0 (by decide)),ite_eq_right (litNe 4 1 (by decide)),ite_eq_right (litNe 4 2 (by decide)),ite_eq_right (litNe 4 3 (by decide)),ite_eq_left rfl]
theorem choiceGraphMark (g:M):at1 goalMarkChoicePR (graphMark g)=at1 (markChoicePR goalRows) g:=by
  rw [choiceDispatch];unfold graphMark
  rw [fstPair,sndPair,ite_eq_right (litNe 4 0 (by decide)),ite_eq_left rfl]

theorem goalPlanControlled:Controlled goalPlan:=compileControlled _ _ _
theorem goalPlanCorrect:goalPlan.Correct:=compiledCorrect _ _ _

/-- Actual local falsity marker step, under the source proof's chosen
existential/disjunctive branch and our own prescribed universal/conjunctive
response. Resource adequacy for the successor is supplied explicitly. -/
theorem goalMarkLocal (f n m i k l:M)
    (h:at3 goalMarkGuardPR (pairN f n) m k=O)
    (live:at1 goalMarkKindPR m≠Z)
    (choose:(at1 goalMarkKindPR m=lit 1∨at1 goalMarkKindPR m=lit 3)→i=at1 goalMarkChoicePR m)
    (hk:k≤ₚl)(hi:i≤ₚl)(ns:at1 goalMarkSuccessPR m≠O):
    let m':=at2 goalMarkNextPR m i
    at3 goalMarkGuardPR (pairN f n) m' l=O∧
      childOf (at1 goalMarkLiteralPR m) i=at1 goalMarkLiteralPR m':=by
  dsimp only
  rcases guardAdmitted _ _ _ _ h with ⟨g,rfl,bad,env⟩|⟨tag,ht,z,rfl,hf,hn,hz⟩
  · rw [nextGraphMark,literalGraphMark,literalGraphMark]
    have li:at1 (markKindPR goalRows) g≠Z:=by rw [kindGraphMark] at live;exact live
    have ch:(at1 (markKindPR goalRows) g=lit 1∨at1 (markKindPR goalRows) g=lit 3)→i=at1 (markChoicePR goalRows) g:=by
      rw [kindGraphMark,choiceGraphMark] at choose;exact choose
    obtain ⟨gb,gl⟩:=markTransition goalPlan 0 goalPlanCorrect g i bad li ch
    exact ⟨guardGraph _ _ _ gb (markNextEnv goalPlan 0 g i k l bad env hk hi),gl⟩
  · have a:f≤ₚl:=leTrans hf hk
    have b:n≤ₚl:=leTrans hn hk
    have c:z≤ₚl:=leTrans hz hk
    rcases tag with _|tag
    · rw [nextEntry0,literalEntry0,literalEntry1]
      have eq:i=n:=by rw [kindEntry0,choiceEntry0] at choose;exact choose (.inr rfl)
      rw [eq]
      exact ⟨guardEntry _ _ _ _ 1 (by decide) a b c,goalStartExact _ _⟩
    rcases tag with _|tag
    · rw [nextEntry1,literalEntry1,literalEntry2]
      exact ⟨guardEntry _ _ _ _ 2 (by decide) a b c,goalNegExact _ _ _⟩
    rcases tag with _|tag
    · rw [nextEntry2,literalEntry2,literalEntry3]
      exact ⟨guardEntry _ _ _ _ 3 (by decide) a b hi,goalWitnessExact _ _ _⟩
    rcases tag with _|tag
    · obtain ⟨g,lm⟩:=entry3Continue f n z i ns
      rw [nextEntry3] at g lm ⊢
      unfold graphMark at g;rw [sndPair] at g
      exact ⟨guardGraph _ _ _ g (by unfold mark;rw [sndPair];exact entryEnvBound _ _ _ _ a b c),lm⟩
    · omega

def goalOutputPR : PR 1:=one entryZ second
theorem goalOutput (f n m k:M)(h:at3 goalMarkGuardPR (pairN f n) m k=O)
    (stop:at1 goalMarkSuccessPR m=O):
    let z:=at1 goalOutputPR m
    at3 verifyPR f (packTwoM n (F z)) (G z)=O:=by
  dsimp only
  rcases guardAdmitted _ _ _ _ h with ⟨g,rfl,_,_⟩|⟨tag,ht,z,rfl,_,_,_⟩
  · exact False.elim (litNe 4 3 (by decide) (by have p:=(successDispatch _).mp stop;unfold graphMark at p;simp only [fstPair] at p;exact p.1))
  · have tagEq:tag=3:=by
      have p:=(successDispatch _).mp stop
      unfold entryMark at p;rw [fstPair] at p
      exact litInjective _ _ p.1
    subst tag
    have out:at1 goalOutputPR (entryMark 3 f n z)=z:=by
      unfold goalOutputPR at1;rw [oneE];change at1 entryZ (G (entryMark 3 f n z))=z
      unfold entryMark;rw [sndPair,(entryFields f n z).2.2]
    rw [out]
    exact (successEntry _ _ _).mp stop

#print axioms goalMarkLocal
#print axioms goalOutput
end PALogic.Spec.PA.Signed.FalsePlan
