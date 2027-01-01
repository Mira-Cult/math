import OrdinalAnalysisAdaptersPAClockReflection436.HardyInflatedReady
import OrdinalAnalysisAdaptersPAClockReflection436.DynamicSourceExecutor
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

/-- A paid source with the actual inflated step receipt program, a numerical
resource index at each source frame, and a fixed syntactic weight per input. -/
structure ReadySourceCode extends PaidSourceCode where
  resource:PR 1
  weight:PR 1

def readyPowerPR {k:Nat}(B l:PR k):PR k:=one PALogic.Spec.PA.Signed.Preproof.power3PR
  (inc (add (one PALogic.Spec.PA.Signed.Preproof.power3PR (two PALogic.Spec.PA.NumericSyntax.mulPR B (inc l))) B))

theorem readyPowerExact {k:Nat}(B l:PR k)(v:Fin k→M): eval (readyPowerPR B l) v=pow3 (S (pow3 (mulM (eval B v) (S (eval l v)))⊕ₚeval B v)):=by
  unfold readyPowerPR
  simp only [oneE,incE,addE,twoE]

def inflatedRankPR {k:Nat}(a:PR k):PR k:=inc (pair (inc (pair a .zero)) .zero)
theorem inflatedRankExact {k:Nat}(a:PR k)(v:Fin k→M):eval (inflatedRankPR a) v=inflationRank (eval a v):=by
  unfold inflatedRankPR inflationRank inflationExponent consN
  simp only [incE,pairE,Equations.zero]

def readyBasePR (C:ReadySourceCode):PR 1:=
  let l:=one C.resource C.seed
  let B:=C.weight
  add (constant 4) (add C.base (add B (add l (readyPowerPR B l))))
def readyBase (C:ReadySourceCode)(q:M):M:=at1 (readyBasePR C) q

def Ready (C:ReadySourceCode)(q p c:M):Prop:=
  lit 4≤ₚc∧at1 C.base q≤ₚc∧at1 C.weight q≤ₚc∧at1 C.resource p≤ₚc∧
    pow3 (S (pow3 (mulM (at1 C.weight q) (S (at1 C.resource p)))⊕ₚat1 C.weight q))≤ₚc

theorem readyBaseExact (C:ReadySourceCode)(q:M):readyBase C q=
    lit 4⊕ₚ(at1 C.base q⊕ₚ(at1 C.weight q⊕ₚ(at1 C.resource (at1 C.seed q)⊕ₚ
      pow3 (S (pow3 (mulM (at1 C.weight q) (S (at1 C.resource (at1 C.seed q))))⊕ₚat1 C.weight q))))) :=by
  unfold readyBase readyBasePR at1
  simp only [addE,constE,readyPowerExact,oneE]
  rfl

theorem readyAtBase (C:ReadySourceCode)(q:M):Ready C q (at1 C.seed q) (readyBase C q):=by
  unfold Ready;rw [readyBaseExact]
  refine ⟨leParts _ _,?_,?_,?_,?_⟩
  · exact leTrans (leParts _ _) (leParts' _ _)
  · exact leTrans (leParts _ _) (leTrans (leParts' _ _) (leParts' _ _))
  · exact leTrans (leParts _ _) (leTrans (leParts' _ _) (leTrans (leParts' _ _) (leParts' _ _)))
  · exact leTrans (leParts' _ _) (leTrans (leParts' _ _) (leTrans (leParts' _ _) (leParts' _ _)))

theorem readyMono (C:ReadySourceCode)(q p c d:M)(r:Ready C q p c)(h:c≤ₚd):Ready C q p d:=
  ⟨leTrans r.1 h,leTrans r.2.1 h,leTrans r.2.2.1 h,leTrans r.2.2.2.1 h,leTrans r.2.2.2.2 h⟩

def readyChallengePR (C:ReadySourceCode):PR 1:=two challengeForPR (inflatedRankPR (one C.rank C.seed)) (readyBasePR C)
def readyChallenge (C:ReadySourceCode)(q:M):M:=at1 (readyChallengePR C) q
theorem readyChallengeExact (C:ReadySourceCode)(q:M):readyChallenge C q=challengeFor (inflationRank (at1 C.rank (at1 C.seed q))) (readyBase C q):=by
  unfold readyChallenge readyChallengePR at1
  simp only [twoE,inflatedRankExact,oneE];rfl

def readyStartPR (C:ReadySourceCode):PR 2:=
  let q:=PR.proj (0:Fin 2)
  let t:=PR.proj (1:Fin 2)
  let p:=one C.seed q
  let a:=inflatedRankPR (one C.rank p)
  let n:=one (readyChallengePR C) q
  pair (two (selectWithin boundaryTest) t (pair a n)) p
def readyStart (C:ReadySourceCode)(q t:M):M:=at2 (readyStartPR C) q t
theorem readyStartExact (C:ReadySourceCode)(q t:M):readyStart C q t=pairN (entry t (inflationRank (at1 C.rank (at1 C.seed q))) (readyChallenge C q)) (at1 C.seed q):=by
  unfold readyStart readyStartPR at2 entry readyChallenge
  simp only [pairE,twoE,inflatedRankExact,oneE,Equations.proj];rfl

def inflationTicksExpr {k:Nat}(t s p b:PR k):PR k:=.comp inflationReceiptTicksPR (Fin.cases t (Fin.cases s (Fin.cases p (fun _=>b))))
theorem inflationTicksExprEval {k:Nat}(t s p b:PR k)(v:Fin k→M):eval (inflationTicksExpr t s p b) v=inflationReceiptTicks (eval t v) (eval s v) (eval p v) (eval b v):=by
  unfold inflationTicksExpr inflationReceiptTicks
  rw [Equations.comp];congr 1
  funext j;refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun j=>Fin.cases ?_ (fun j=>Fin.cases ?_ (fun j=>j.elim0) j) j) j) j <;> rfl

/-- On a terminal child no further ordinal work is required; on every live
child pay the full actual inflated receipt and reserve before exposing it. -/
def readyNextPR (C:ReadySourceCode):PR 3:=
  let z:=PR.proj (0:Fin 3)
  let q:=PR.proj (1:Fin 3)
  let t:=PR.proj (2:Fin 3)
  let j:=one first z
  let p:=one second z
  let n:=one (readyChallengePR C) q
  let s:=two runPR j n
  let c:=one second s
  let child:=two C.next p c
  let proof:=two C.receipt p c
  let b:=one C.rank child
  let tick:=inflationTicksExpr (sub t j) s proof b
  eqIf (one C.stop p) (constant 1) z
    (eqIf (one C.stop child) (constant 1) (pair j child) (pair (add j tick) child))
def readyNext (C:ReadySourceCode)(z q t:M):M:=at3 (readyNextPR C) z q t

theorem readyNextExact (C:ReadySourceCode)(j p q t:M):
    let s:=at2 runPR j (readyChallenge C q)
    let c:=G s
    let child:=at2 C.next p c
    let proof:=at2 C.receipt p c
    let b:=at1 C.rank child
    readyNext C (pairN j p) q t=if at1 C.stop p=O then pairN j p else
      if at1 C.stop child=O then pairN j child else
      pairN (j⊕ₚinflationReceiptTicks (t⊖ₚj) s proof b) child:=by
  dsimp only
  unfold readyNext readyNextPR at3
  simp only [eqIfE',pairE,oneE,twoE,addE,subE,Equations.proj,constE,fE,gE,inflationTicksExprEval]
  change (if at1 C.stop (G (pairN j p))=O then pairN j p else
    if at1 C.stop (at2 C.next (G (pairN j p)) (G (at2 runPR (F (pairN j p)) (readyChallenge C q))))=O then
      pairN (F (pairN j p)) (at2 C.next (G (pairN j p)) (G (at2 runPR (F (pairN j p)) (readyChallenge C q)))) else
      pairN (F (pairN j p)⊕ₚinflationReceiptTicks (t⊖ₚF (pairN j p))
        (at2 runPR (F (pairN j p)) (readyChallenge C q))
        (at2 C.receipt (G (pairN j p)) (G (at2 runPR (F (pairN j p)) (readyChallenge C q))))
        (at1 C.rank (at2 C.next (G (pairN j p)) (G (at2 runPR (F (pairN j p)) (readyChallenge C q))))))
        (at2 C.next (G (pairN j p)) (G (at2 runPR (F (pairN j p)) (readyChallenge C q)))))=_
  rw [fstPair,sndPair]

def readyExecPR (C:ReadySourceCode):PR 3:=.recN (readyStartPR C) (three (readyNextPR C) (.proj 0) (.proj 2) (.proj 3))
def readyExec (C:ReadySourceCode)(i q t:M):M:=at3 (readyExecPR C) i q t
theorem readyExecZero (C:ReadySourceCode)(q t:M):readyExec C Z q t=readyStart C q t:=by unfold readyExec at3 readyExecPR;rw [Equations.recZ];rfl
theorem readyExecSucc (C:ReadySourceCode)(i q t:M):readyExec C (S i) q t=readyNext C (readyExec C i q t) q t:=by
  unfold readyExec at3 readyExecPR
  simp only [Equations.recS,Aperture.PRA.Packed.Parametric.threeEActual,Equations.proj]
  rfl

#print axioms readyBaseExact
#print axioms readyAtBase
#print axioms readyNextExact
end Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
