import OrdinalAnalysisAdaptersPAClockReflection436.DynamicChallengeEntry
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA.LiteralDiagonal.StepDown
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

/-- Concrete finite source machine interface. All programs are literal PR
ASTs; local laws are not inferred from mere host well-foundedness.
Guard is parameterized by the original input. -/
structure PaidSourceCode where
  seed :PR 1
  guard :PR 2
  rank :PR 1
  base :PR 1
  stop :PR 1
  next :PR 2
  receipt :PR 2
def paidChallengePR (C:PaidSourceCode):PR 1:=two challengeForPR (one C.rank C.seed) C.base
def paidChallenge (C:PaidSourceCode)(q:M):M:=at1 (paidChallengePR C) q
theorem paidChallengeExact (C:PaidSourceCode)(q:M):
    paidChallenge C q=challengeFor (at1 C.rank (at1 C.seed q)) (at1 C.base q):=by
  unfold paidChallenge paidChallengePR at1;rw [twoE,oneE];rfl
def paidStartPR (C:PaidSourceCode):PR 2:=
  let q:=PR.proj (0:Fin 2)
  let t:=PR.proj (1:Fin 2)
  let p:=one C.seed q
  let a:=one C.rank p
  let n:=one (paidChallengePR C) q
  pair (two (selectWithin boundaryTest) t (pair a n)) p
def paidStart (C:PaidSourceCode)(q t:M):M:=at2 (paidStartPR C) q t
theorem paidStartExact (C:PaidSourceCode)(q t:M):
    paidStart C q t=pairN (entry t (at1 C.rank (at1 C.seed q)) (paidChallenge C q)) (at1 C.seed q):=by
  unfold paidStart paidStartPR at2 entry paidChallenge
  simp only [pairE,twoE,oneE,Equations.proj]
  rfl
def paidNextPR (C:PaidSourceCode):PR 3:=
  let z:=PR.proj (0:Fin 3)
  let q:=PR.proj (1:Fin 3)
  let t:=PR.proj (2:Fin 3)
  let j:=one first z
  let p:=one second z
  let n:=one (paidChallengePR C) q
  let s:=two runPR j n
  let c:=one second s
  let h:=two C.receipt p c
  let k:=three stackHitPR (sub t j) s h
  eqIf (one C.stop p) (constant 1) z
    (pair (add j (inc k)) (two C.next p c))
def paidNext (C:PaidSourceCode)(z q t:M):M:=at3 (paidNextPR C) z q t
theorem paidNextExact (C:PaidSourceCode)(j p q t:M):
    let n:=paidChallenge C q
    let s:=at2 runPR j n
    let c:=G s
    let h:=at2 C.receipt p c
    paidNext C (pairN j p) q t=
      if at1 C.stop p=O then pairN j p else
      pairN (j⊕ₚS (stackHit (t⊖ₚj) s h)) (at2 C.next p c):=by
  dsimp only
  unfold paidNext paidNextPR at3
  simp only [eqIfE',pairE,oneE,twoE,Aperture.PRA.Packed.Parametric.threeEActual,incE,addE,subE,Equations.proj,constE,fE,gE]
  change (if at1 C.stop (G (pairN j p))=O then pairN j p else
    pairN (F (pairN j p)⊕ₚS (stackHit (t⊖ₚF (pairN j p))
      (at2 runPR (F (pairN j p)) (paidChallenge C q))
      (at2 C.receipt (G (pairN j p)) (G (at2 runPR (F (pairN j p)) (paidChallenge C q))))))
      (at2 C.next (G (pairN j p)) (G (at2 runPR (F (pairN j p)) (paidChallenge C q)))))=_
  rw [fstPair,sndPair]
def paidExecPR (C:PaidSourceCode):PR 3:=.recN (paidStartPR C)
  (three (paidNextPR C) (.proj 0) (.proj 2) (.proj 3))
def paidExec (C:PaidSourceCode)(i q t:M):M:=at3 (paidExecPR C) i q t
theorem paidExecZero (C:PaidSourceCode)(q t:M):paidExec C Z q t=paidStart C q t:=by
  unfold paidExec at3 paidExecPR
  rw [Equations.recZ];rfl
theorem paidExecSucc (C:PaidSourceCode)(i q t:M):
    paidExec C (S i) q t=paidNext C (paidExec C i q t) q t:=by
  unfold paidExec at3 paidExecPR
  simp only [Equations.recS,Aperture.PRA.Packed.Parametric.threeEActual,Equations.proj]
  rfl
/-- Model-local transition obligation. The caller must prove proper source
admission and exact rule/receipt readback for its actual numerical code. -/
structure PaidSourceLocal (C:PaidSourceCode)(q:M):Prop where
  seedGuard :at2 C.guard (at1 C.seed q) q=O
  seedRank :validM (at1 C.rank (at1 C.seed q))=O
  step :∀ p c:M,at2 C.guard p q=O→at1 C.stop p≠O→at1 C.base q≤ₚc→
    let child:=at2 C.next p c
    let proof:=at2 C.receipt p c
    at2 C.guard child q=O∧stepAccept proof∧topM proof=at1 C.rank p∧
      bottomM proof=appendM (at1 C.rank child) (consN Z Z)∧baseM proof≤ₚc

private theorem runSuffix (t j n:M)(hj:j≤ₚt):
    runState (t⊖ₚj) (at2 runPR j n)=at2 runPR t n := by
  rw [←runStateDiagonal j n,←runStateAdd,invSub _ _ hj,runStateDiagonal]
private theorem runAfter (j u n:M):runState u (at2 runPR j n)=at2 runPR (j⊕ₚu) n := by
  rw [←runStateDiagonal j n,←runStateAdd,runStateDiagonal]
/-- Literal bounded execution preserves the exact source ordinal at the
actual physical stack position. If still nonterminal after i source steps,
at least i physical stack ticks have been consumed. -/
theorem paidInvariant (C:PaidSourceCode)(q t:M)(A:PaidSourceLocal C q)
    (term:at2 remainingPR (paidChallenge C q) t=Z)(i:M):
    let z:=paidExec C i q t
    let j:=F z
    let p:=G z
    j≤ₚt∧at2 C.guard p q=O∧at1 C.rank p=diagonalRank (paidChallenge C q) j∧
      (at1 C.stop p≠O→i≤ₚj) := by
  dsimp only
  let n:=paidChallenge C q
  apply Model.induction (fun i=>
    F (paidExec C i q t)≤ₚt∧at2 C.guard (G (paidExec C i q t)) q=O∧
      at1 C.rank (G (paidExec C i q t))=diagonalRank n (F (paidExec C i q t))∧
      (at1 C.stop (G (paidExec C i q t))≠O→i≤ₚF (paidExec C i q t)))
    (by unfold paidExec diagonalRank LEq;pra_matrix)
  · rw [paidExecZero,paidStartExact,fstPair,sndPair]
    have h:=challengeEntry t (at1 C.rank (at1 C.seed q)) (at1 C.base q) A.seedRank (by rw [←paidChallengeExact];exact term)
    dsimp only at h
    rw [←paidChallengeExact] at h
    exact ⟨h.1,A.seedGuard,h.2.1.symm,fun _=>leZ _⟩
  · intro i ih
    let z:=paidExec C i q t
    let j:=F z
    let p:=G z
    have eq:pairN j p=paidExec C i q t:=decodePair _
    change j≤ₚt∧at2 C.guard p q=O∧at1 C.rank p=diagonalRank n j∧(at1 C.stop p≠O→i≤ₚj) at ih
    rw [paidExecSucc,←eq,paidNextExact]
    by_cases stop:at1 C.stop p=O
    · rw [ite_eq_left stop,fstPair,sndPair]
      exact ⟨ih.1,ih.2.1,ih.2.2.1,fun e=>False.elim (e stop)⟩
    · rw [ite_eq_right stop,fstPair,sndPair]
      let s:=at2 runPR j n
      let c:=G s
      let proof:=at2 C.receipt p c
      let child:=at2 C.next p c
      let u:=t⊖ₚj
      let k:=stackHit u s proof
      have b:at1 C.base q≤ₚc:=by
        have le:=challengeBaseLe (at1 C.rank (at1 C.seed q)) (at1 C.base q)
        rw [←paidChallengeExact] at le
        exact leTrans le (diagonalValueGe n j)
      have localRule:=A.step p c ih.2.1 stop b
      dsimp only at localRule
      have terminal:F (runState u s)=Z:=by
        change F (runState (t⊖ₚj) (at2 runPR j n))=Z
        rw [runSuffix _ _ _ ih.1]
        rw [remainingModel] at term;exact term
      have top:topM proof=rankM s:=localRule.2.2.1.trans ih.2.2.1
      have paid:=stackReceiptPaid u s proof (at1 C.rank child) localRule.2.1 top localRule.2.2.2.2 localRule.2.2.2.1 terminal
      dsimp only at paid
      change (j⊕ₚS k≤ₚt∧at2 C.guard child q=O∧at1 C.rank child=diagonalRank n (j⊕ₚS k)∧
        (at1 C.stop child≠O→S i≤ₚj⊕ₚS k))
      have sum:j⊕ₚu=t:=invSub _ _ ih.1
      refine ⟨by rw [←sum];exact leAddLeft _ paid.1,localRule.1,?_,fun _=>?_⟩
      · have e:=paid.2.1
        change rankM (runState (S k) (at2 runPR j n))=at1 C.rank child at e
        rw [runAfter] at e
        exact e.symm
      · have le:=leSucc (ih.2.2.2 stop)
        rw [addS]
        exact leTrans le (leSucc (leParts _ _))
/-- No abstract totality is assumed: t+1 bounded PR iterations on a
supplied t-step terminal original run reach an actual admitted stop. -/
theorem paidTerminates (C:PaidSourceCode)(q t:M)(A:PaidSourceLocal C q)
    (term:at2 remainingPR (paidChallenge C q) t=Z):
    let p:=G (paidExec C (S t) q t)
    at2 C.guard p q=O∧at1 C.stop p=O := by
  dsimp only
  have h:=paidInvariant C q t A term (S t)
  dsimp only at h
  refine ⟨h.2.1,?_⟩
  by_contra e
  have le:=leTrans (h.2.2.2 e) h.1
  exact notLT _ le
#print axioms paidInvariant
#print axioms paidTerminates
end Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
