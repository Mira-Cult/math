import OrdinalAnalysisAdaptersPAClockReflection436.PairedPrefixTransitions
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
namespace PALogic.Spec.PA.Signed.PairedPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed
open PALogic.Spec.PA.Signed.NormalizedIdentity (normalM viewM)
open PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix (rawL rawR leftImp rightImp)
open Aperture.PRA.LiteralDiagonal.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem ln (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem w2Exact (f:M)(h:sourceValid f)(t:tag f=lit 7∨tag f=lit 9):
    w2 f=consN (rawNeg (rawL (root f))) (consN (rawPos (rawR (root f))) (base f)):=by
  rcases t with t|t
  · rw [w2,root7 f h t,Identity.disjExtendImp,leftImp,rightImp]
  · rw [w2,root9 f h t,Identity.disjExtendImp,leftImp,rightImp]

theorem w4Exact (f:M)(h:sourceValid f)(t:tag f=lit 9):
    w4 f=consN (rawNeg (rawL (rawR (root f)))) (consN (rawPos (rawR (rawR (root f)))) (w2 f)):=by
  rw [w4,root9 f h t,rightImp,Identity.disjExtendImp,leftImp,rightImp]

theorem rootMember (f:M):member (rawPos (root f)) (base f):=by
  unfold base;rw [GroundedMP.frameEndExact];exact memberHead _ _

theorem phase0Local (s i:M)(t:stage s=Z):
    member (rprincipal (ruleM s i)) (endM s)∧unaryIntro (rbranch (ruleM s i)) (endM s) (nextEnd s i):=by
  have nk:nextKind s i=Z:=by rw [nextKindExact,kindAt,t,ite_eq_right (show (Z:M)≠lit 2 from ln 0 2 (by decide)),ite_eq_right (show (Z:M)≠lit 3 from ln 0 3 (by decide))]
  rw [ruleExact,ruleAt,t,ite_eq_left rfl,endByStage s 0 (by decide) t,nextEndExact,ite_eq_left nk,prefixPayload _ _ nk,t,show S (Z:M)=lit 1 from rfl,endAtStage _ 1 (by decide)]
  simp only [rprincipal,rbranch,viewM,fstPair,sndPair,endStageValue]
  exact ⟨rootMember _,fun _ h=>h⟩

theorem phase1Local (s i d:M)(h:Valid s d)(t:stage s=O):
    member (rprincipal (ruleM s i)) (endM s)∧unaryIntro (rbranch (ruleM s i)) (endM s) (nextEnd s i):=by
  have nk:nextKind s i=Z:=by rw [nextKindExact,kindAt,t,ite_eq_right (show (O:M)≠lit 2 from ln 1 2 (by decide)),ite_eq_right (show (O:M)≠lit 3 from ln 1 3 (by decide))]
  rw [ruleExact,ruleAt,t,ite_eq_right (show (O:M)≠Z from ln 1 0 (by decide)),ite_eq_left rfl,endByStage s 1 (by decide) t,nextEndExact,ite_eq_left nk,prefixPayload _ _ nk,t,show S (O:M)=lit 2 from rfl,endAtStage _ 2 (by decide)]
  simp only [rprincipal,rbranch,viewM,fstPair,sndPair,endStageValue]
  have ht:tag (frame s)=lit 7∨tag (frame s)=lit 9:=h.2.2.1.elim (fun z=>.inl z.1) (fun z=>.inr z.1)
  rw [w1,w2Exact _ h.1 ht]
  exact ⟨memberTail _ _ _ (rootMember _),(twoDisjunctSteps _ _ _ _ (fun _ ha=>ha)).2⟩

theorem phase2NineLocal (s i d:M)(h:Valid s d)(t:stage s=lit 2)(ht:tag (frame s)=lit 9):
    member (rprincipal (ruleM s i)) (endM s)∧unaryIntro (rbranch (ruleM s i)) (endM s) (nextEnd s i):=by
  have neq:tag (frame s)≠lit 7:=by rw [ht];exact ln 9 7 (by decide)
  have nk:nextKind s i=Z:=by rw [nextKindExact,kindAt,t,ite_eq_left rfl,ite_eq_right neq]
  rw [ruleExact,ruleAt,t,ite_eq_right (show (lit 2:M)≠Z from ln 2 0 (by decide)),ite_eq_right (show (lit 2:M)≠O from ln 2 1 (by decide)),ite_eq_left rfl,ite_eq_right neq,endByStage s 2 (by decide) t,nextEndExact,ite_eq_left nk,prefixPayload _ _ nk,t,show S (lit 2:M)=lit 3 from rfl,endAtStage _ 3 (by decide)]
  simp only [rprincipal,rbranch,viewM,fstPair,sndPair,endStageValue]
  refine ⟨?_,fun _ ha=>ha⟩
  rw [w2Exact _ h.1 (.inr ht)]
  exact memberTail _ _ _ (memberHead _ _)

theorem phase3Local (s i d:M)(h:Valid s d)(t:stage s=lit 3)(ht:tag (frame s)=lit 9):
    member (rprincipal (ruleM s i)) (endM s)∧unaryIntro (rbranch (ruleM s i)) (endM s) (nextEnd s i):=by
  have endeq:nextEnd s i=w4 (frame s):=by
    by_cases z:F (eq9M (frame s))=Z
    · have nk:nextKind s i=Z:=by rw [nextKindExact,kindAt,t,ite_eq_right (ln 3 2 (by decide)),ite_eq_left rfl,ite_eq_left z]
      rw [nextEndExact,ite_eq_left nk,prefixPayload _ _ nk,t,show S (lit 3:M)=lit 4 from rfl,endAtStage _ 4 (by decide)];rfl
    · obtain ⟨k,hq⟩:F (eq9M (frame s))=O∧PairedProper.Valid (normalM (G (eq9M (frame s)))):=by
        rcases eq9State _ h.1 ht with a|a
        · exact ⟨a.1,(eq9Target _ h.1 ht a.1).1⟩
        · exact False.elim (z a.1)
      have nk:nextKind s i=O:=by rw [nextKindExact,kindAt,t,ite_eq_right (ln 3 2 (by decide)),ite_eq_left rfl,ite_eq_right z]
      rw [nextEndExact,ite_eq_right (by rw [nk];exact Equations.nz _),ite_eq_left nk,pairedPayload _ _ nk,ite_eq_right (by rw [ht];exact ln 9 7 (by decide))]
      exact (eq9Target _ h.1 ht k).2
  rw [ruleExact,ruleAt,t,ite_eq_right (show (lit 3:M)≠Z from ln 3 0 (by decide)),ite_eq_right (show (lit 3:M)≠O from ln 3 1 (by decide)),ite_eq_right (ln 3 2 (by decide)),ite_eq_left rfl,endByStage s 3 (by decide) t,endeq]
  simp only [rprincipal,rbranch,viewM,fstPair,sndPair,endStageValue]
  rw [w3,w4Exact _ h.1 ht]
  refine ⟨memberTail _ _ _ ?_,(twoDisjunctSteps _ _ _ _ (fun _ ha=>ha)).2⟩
  rw [w2Exact _ h.1 (.inr ht)]
  exact memberTail _ _ _ (memberHead _ _)

theorem phase2SevenLocal (s i d:M)(h:Valid s d)(t:stage s=lit 2)(ht:tag (frame s)=lit 7):
    member (rprincipal (ruleM s i)) (endM s)∧unaryIntro (rbranch (ruleM s i)) (endM s) (nextEnd s i):=by
  rw [ruleExact,ruleAt,t,ite_eq_right (show (lit 2:M)≠Z from ln 2 0 (by decide)),ite_eq_right (show (lit 2:M)≠O from ln 2 1 (by decide)),ite_eq_left rfl,ite_eq_left ht,endByStage s 2 (by decide) t]
  simp only [rprincipal,rbranch,viewM,fstPair,sndPair,endStageValue]
  refine ⟨by rw [w2Exact _ h.1 (.inl ht)];exact memberHead _ _,?_⟩
  by_cases z:i=Z
  · have nk:nextKind s i=lit 2:=by rw [nextKindExact,kindAt,t,ite_eq_left rfl,ite_eq_left ht,ite_eq_left z]
    rw [ite_eq_left z,nextEndExact,ite_eq_right (by rw [nk];exact ln 2 0 (by decide)),ite_eq_right (by rw [nk];exact ln 2 1 (by decide)),ite_eq_left nk,resourcePayload _ _ nk,resourceReachEnd]
    have absent:member (pairN (lit 3) Z) (w2 (frame s)):=by
      rw [w2Exact _ h.1 (.inl ht)]
      exact memberTail _ _ _ (memberTail _ _ _ h.2.2.2)
    intro a ha
    by_cases n:witness (frame s)=Z
    · rw [ite_eq_left n,memLit,absLit,memberCons,memberCons] at ha
      rw [memberCons]
      rcases ha with e|e|e
      · exact .inl e
      · exact .inr (e.symm ▸ absent)
      · exact False.elim (memberZero _ e)
    · rw [ite_eq_right n,memLit,absLit,memberCons,memberCons] at ha
      rw [memberCons]
      rcases ha with e|e|e
      · exact .inr (e.symm ▸ absent)
      · exact .inl e
      · exact False.elim (memberZero _ e)
  · have nk:nextKind s i=O:=by rw [nextKindExact,kindAt,t,ite_eq_left rfl,ite_eq_left ht,ite_eq_right z]
    rw [ite_eq_right z,nextEndExact,ite_eq_right (by rw [nk];exact Equations.nz _),ite_eq_left nk,pairedPayload _ _ nk,ite_eq_left ht,(pair7Target _ h.1 ht).2]
    exact fun _ ha=>ha

#print axioms phase0Local
#print axioms phase1Local
#print axioms phase2NineLocal
#print axioms phase3Local
#print axioms phase2SevenLocal
end PALogic.Spec.PA.Signed.PairedPrefix
