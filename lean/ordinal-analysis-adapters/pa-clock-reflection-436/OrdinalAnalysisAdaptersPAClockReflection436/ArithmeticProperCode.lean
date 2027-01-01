import OrdinalAnalysisAdaptersPAClockReflection436.ArithmeticSourceIngress
import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedIdentityRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Arithmetic.Proper
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Arithmetic
open PALogic.Spec.PA.Signed.NormalizedIdentity PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem nz (n:Nat)(h:n≠0):(lit n:M)≠Z:=fun e=>h (litInjective _ _ e)
private theorem ne (n m:Nat)(h:n≠m):(lit n:M)≠lit m:=fun e=>h (litInjective _ _ e)

/-- Real arithmetic proof state keeps the selected original true formula
and the side sequent. At a disjunction the existing arithmetic evaluator
selects a true side; the proper unary rule adds that side only, rather
than the historical convenience of adding both sides. -/
def selectedPR :PR 2:=one first (three arithNextPR (.proj 0) (.proj 1) .zero)
def selected (p i:M):M:=at2 selectedPR p i
theorem selectedExact (p i:M):selected p i=arithForm (arithNext p i Z):=by
  unfold selected selectedPR at2
  simp only [oneE,Aperture.PRA.Packed.Parametric.threeEActual,Equations.proj,Equations.zero];rfl

def nextPayloadPR :PR 2:=
  let p:=PR.proj (0:Fin 2)
  arithNode selectedPR (Identity.prepend selectedPR (one second p))
def nextPayload (p i:M):M:=at2 nextPayloadPR p i
theorem nextPayloadExact (p i:M):nextPayload p i=arithNodeM (selected p i) (consN (selected p i) (arithSeq p)):=by
  unfold nextPayload nextPayloadPR arithNode Identity.prepend at2
  simp only [pairE,incE,oneE,Equations.proj];rfl

def disjSidePR :PR 2:=
  let a:=Identity.lhsView arithRulePR
  eqIf (two signedTruthPR a .zero) (constant 1) .zero (constant 1)
def disjSide (p i:M):M:=at2 disjSidePR p i
theorem disjSideExact (p i:M):disjSide p i=if signedTruth (F (G (arithRule p i))) Z then Z else O:=by
  unfold disjSide disjSidePR at2
  simp only [eqIfE',twoE,Identity.lhsView,oneE,Equations.zero,constE,fE,gE,arithRuleRead,Equations.proj]
  have rr:eval arithRulePR (push p (push i Fin.elim0))=arithRule p i:=arithRuleRead p i
  rw [rr]
  change (if at2 signedTruthPR (F (G (arithRule p i))) (Z:M)=O then (Z:M) else O)=_
  rw [signedTruthExact]

def rulePR :PR 2:=
  let t:=one first arithRulePR
  let side:=eqIf t (constant 2) disjSidePR (eqIf t (constant 1) (chooseZero (.proj 1) .zero (constant 1)) .zero)
  view t (one first (.proj 0)) side selectedPR
def ruleM (p i:M):M:=at2 rulePR p i
theorem ruleExact (p i:M):ruleM p i=viewM (F (arithRule p i)) (arithForm p)
  (if F (arithRule p i)=lit 2 then disjSide p i else if F (arithRule p i)=O then cond i Z O else Z) (selected p i):=by
  unfold ruleM rulePR view at2
  simp only [pairE,eqIfE',oneE,fE,constE,chooseE,Equations.proj,Equations.zero]
  have rr:eval arithRulePR (push p (push i Fin.elim0))=arithRule p i:=arithRuleRead p i
  have v0:push p (push i Fin.elim0) 0=p:=rfl
  have v1:push p (push i Fin.elim0) 1=i:=rfl
  rw [rr,v0,v1];rfl

def endPR :PR 1:=second
def rankPR :PR 1:=two scaledRankPR .zero arithCountPR
def capPR :PR 1:=one resourceBoundPR endPR
def terminalPR :PR 1:=eqIf (one first (two arithRulePR (.proj 0) .zero)) .zero (constant 1) .zero

theorem rankExact (p:M):at1 rankPR p=scaledRank Z (arithCount p):=by
  unfold rankPR at1
  rw [twoE,Equations.zero];rfl

theorem nextValid (p i:M)(h:arithValid p Z)(live:F (arithRule p i)≠Z):arithValid (nextPayload p i) Z∧arithCount (nextPayload p i)<ₚarithCount p:=by
  have r:= (arithReduction p i Z h).resolve_left (fun z=>live (arithLeafStable p i Z z).1)
  rw [nextPayloadExact]
  refine ⟨arithNodeValid _ _ _ (memberHead _ _) ?_ ?_,?_⟩
  · rw [selectedExact];exact r.2.1.2.1
  · rw [selectedExact];exact r.2.1.2.2
  · rw [arithNodeRank,selectedExact,←arithCountRead];exact r.2.2

/-- Actual retained child has one selected formula, so the local
proper unary premise contract is immediate. -/
theorem stepLocal (p i:M)(h:arithValid p Z):
    let v:=ruleM p i
    member (F (G v)) (arithSeq p)∧unaryIntro (G (G (G v))) (arithSeq p) (arithSeq (nextPayload p i)):=by
  dsimp only
  rw [ruleExact,viewM,sndPair,fstPair,sndPair,sndPair,nextPayloadExact]
  simp only [arithSeq,arithNodeM,sndPair]
  exact ⟨h.1,fun _ hr=>hr⟩

theorem terminalActual (p:M)(h:arithValid p Z)(t:at1 terminalPR p=O):arithLeaf p Z:=by
  unfold terminalPR at1 at t
  simp only [eqIfE',oneE,twoE,Equations.proj,Equations.zero,constE,fE,arithRuleRead] at t
  change (if F (arithRule p Z)=Z then O else Z)=O at t
  have q:F (arithRule p Z)=Z:=by by_contra q;rw [ite_eq_right q] at t;exact Equations.nz _ t.symm
  exact (arithReduction p Z Z h).resolve_right (fun z=>z.1 q)

#print axioms nextValid
#print axioms stepLocal
#print axioms terminalActual
end PALogic.Spec.PA.Signed.Arithmetic.Proper
