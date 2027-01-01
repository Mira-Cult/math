import OrdinalAnalysisAdaptersPAClockReflection436.ReadySourceCode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA.LiteralDiagonal.StepDown
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

/-- The remaining local interface is explicit. Every nonterminal successor
must carry an actual accepted inflated receipt and its resource bound;
terminal successors need only their actual source admission. -/
structure ReadySourceLocal (C:ReadySourceCode)(q:M):Prop where
  seedGuard:at2 C.guard (at1 C.seed q) q=O
  seedRank:validM (inflationRank (at1 C.rank (at1 C.seed q)))=O
  step:∀ p c:M,at2 C.guard p q=O→at1 C.stop p≠O→Ready C q p c→
    let child:=at2 C.next p c
    let proof:=at2 C.receipt p c
    at2 C.guard child q=O∧(at1 C.stop child≠O→at1 C.rank child≠Z∧at1 C.resource child≤ₚc∧
      stepAccept proof∧topM proof=inflationRank (at1 C.rank p)∧
      bottomM proof=inflationLimit (at1 C.rank child)∧baseM proof≤ₚc)

private theorem runSuffix (t j n:M)(hj:j≤ₚt):runState (t⊖ₚj) (at2 runPR j n)=at2 runPR t n:=by
  rw [←runStateDiagonal j n,←runStateAdd,invSub _ _ hj,runStateDiagonal]
private theorem runAfter (j u n:M):runState u (at2 runPR j n)=at2 runPR (j⊕ₚu) n:=by
  rw [←runStateDiagonal j n,←runStateAdd,runStateDiagonal]

/-- Bounded original execution with quantitative readiness preserved before
every live source step. Exact rank agreement is needed only for live frames;
a genuinely terminal child is returned immediately. -/
theorem readyInvariant (C:ReadySourceCode)(q t:M)(A:ReadySourceLocal C q)
    (term:at2 remainingPR (readyChallenge C q) t=Z)(i:M):
    let z:=readyExec C i q t
    let j:=F z
    let p:=G z
    j≤ₚt∧at2 C.guard p q=O∧(at1 C.stop p≠O→
      inflationRank (at1 C.rank p)=diagonalRank (readyChallenge C q) j∧
      Ready C q p (diagonalValue (readyChallenge C q) j)∧i≤ₚj):=by
  dsimp only
  let n:=readyChallenge C q
  apply Model.induction (fun i=>F (readyExec C i q t)≤ₚt∧at2 C.guard (G (readyExec C i q t)) q=O∧
    (at1 C.stop (G (readyExec C i q t))≠O→
      inflationRank (at1 C.rank (G (readyExec C i q t)))=diagonalRank n (F (readyExec C i q t))∧
      Ready C q (G (readyExec C i q t)) (diagonalValue n (F (readyExec C i q t)))∧i≤ₚF (readyExec C i q t)))
    (by unfold readyExec inflationRank inflationExponent diagonalRank diagonalValue Ready pow3 mulM LEq;pra_matrix)
  · rw [readyExecZero,readyStartExact,fstPair,sndPair]
    have h:=challengeEntry t (inflationRank (at1 C.rank (at1 C.seed q))) (readyBase C q) A.seedRank (by rw [←readyChallengeExact];exact term)
    dsimp only at h
    rw [←readyChallengeExact] at h
    exact ⟨h.1,A.seedGuard,fun _=>⟨h.2.1.symm,readyMono _ _ _ _ _ (readyAtBase C q) h.2.2,leZ _⟩⟩
  · intro i ih
    let z:=readyExec C i q t
    let j:=F z
    let p:=G z
    have eq:pairN j p=readyExec C i q t:=decodePair _
    change j≤ₚt∧at2 C.guard p q=O∧(at1 C.stop p≠O→inflationRank (at1 C.rank p)=diagonalRank n j∧Ready C q p (diagonalValue n j)∧i≤ₚj) at ih
    rw [readyExecSucc,←eq,readyNextExact]
    by_cases stop:at1 C.stop p=O
    · rw [ite_eq_left stop,fstPair,sndPair]
      exact ⟨ih.1,ih.2.1,fun e=>False.elim (e stop)⟩
    · rw [ite_eq_right stop]
      let s:=at2 runPR j n
      let c:=G s
      let child:=at2 C.next p c
      let proof:=at2 C.receipt p c
      let b:=at1 C.rank child
      let u:=t⊖ₚj
      let tick:=inflationReceiptTicks u s proof b
      have live:=ih.2.2 stop
      have localRule:=A.step p c ih.2.1 stop live.2.1
      dsimp only at localRule
      change (F (if at1 C.stop child=O then pairN j child else pairN (j⊕ₚtick) child)≤ₚt)∧
        at2 C.guard (G (if at1 C.stop child=O then pairN j child else pairN (j⊕ₚtick) child)) q=O∧_
      by_cases childStop:at1 C.stop child=O
      · rw [ite_eq_left childStop,fstPair,sndPair]
        exact ⟨ih.1,localRule.1,fun e=>False.elim (e childStop)⟩
      · rw [ite_eq_right childStop,fstPair,sndPair]
        have r:=localRule.2 childStop
        have hc:lit 4≤ₚc:=live.2.1.1
        have terminal:F (runState u s)=Z:=by
          change F (runState (t⊖ₚj) (at2 runPR j n))=Z
          rw [runSuffix _ _ _ ih.1]
          rw [remainingModel] at term;exact term
        have top:topM proof=rankM s:=r.2.2.2.1.trans live.1
        have paid:=inflationReceiptReady u s proof b (S (S n)) (at1 C.weight q) (at1 C.resource child)
          r.1 hc r.2.2.1 top r.2.2.2.2.2 r.2.2.2.2.1 (runRankDomainD n j) terminal live.2.1.2.2.1 r.2.1
        dsimp only at paid
        have sum:j⊕ₚu=t:=invSub _ _ ih.1
        have bound:=leAddLeft j paid.2.1
        rw [sum] at bound
        change j⊕ₚtick≤ₚt∧at2 C.guard child q=O∧(at1 C.stop child≠O→inflationRank b=diagonalRank n (j⊕ₚtick)∧Ready C q child (diagonalValue n (j⊕ₚtick))∧S i≤ₚj⊕ₚtick)
        refine ⟨bound,localRule.1,fun _=>?_⟩
        have er:=paid.2.2.1
        change rankM (runState tick (at2 runPR j n))=inflationRank b at er
        rw [runAfter] at er
        have grow:=paid.2.2.2.2.2.1
        have rr:=paid.2.2.2.2.2.2
        change c<ₚG (runState tick (at2 runPR j n)) at grow
        change pow3 (S (pow3 (mulM (at1 C.weight q) (S (at1 C.resource child)))⊕ₚat1 C.weight q))≤ₚG (runState tick (at2 runPR j n)) at rr
        rw [runAfter] at grow rr
        have weak:c≤ₚdiagonalValue n (j⊕ₚtick):=leTrans (leStep c) grow
        refine ⟨er.symm,⟨leTrans hc weak,leTrans live.2.1.2.1 weak,leTrans live.2.1.2.2.1 weak,leTrans r.2.1 weak,rr⟩,?_⟩
        rcases casesZS tick with zt|⟨v,zt⟩
        · exact False.elim (paid.1 zt)
        · rw [zt,addS]
          exact leTrans (leSucc live.2.2) (leSucc (leParts _ _))

/-- The actual t+1 bounded iterations reach an admitted terminal frame.
This is a local-law-parametric theorem, not a claim the concrete source
laws have already been installed. -/
theorem readyTerminates (C:ReadySourceCode)(q t:M)(A:ReadySourceLocal C q)
    (term:at2 remainingPR (readyChallenge C q) t=Z):
    let p:=G (readyExec C (S t) q t)
    at2 C.guard p q=O∧at1 C.stop p=O:=by
  dsimp only
  have h:=readyInvariant C q t A term (S t)
  dsimp only at h
  refine ⟨h.2.1,?_⟩
  by_contra e
  exact notLT _ (leTrans ((h.2.2 e).2.2) h.1)

#print axioms readyInvariant
#print axioms readyTerminates
end Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
