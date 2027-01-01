import OrdinalAnalysisAdaptersPAClockReflection436.GroundInductionSyntax
import OrdinalAnalysisAdaptersPAClockReflection436.GroundedMPSourceTemplate
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Induction
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Aperture.PRA.Model M]

private theorem impValid (a b:M)(ha:at1 formHeightPR a≠Z)(hb:at1 formHeightPR b≠Z):
    at1 formHeightPR (rawImp a b)≠Z := by
  rw [formImp];exact (bPos _ _).mpr ⟨ha,hb⟩
private theorem allValid (x a:M)(ha:at1 formHeightPR a≠Z):
    at1 formHeightPR (rawAll x a)≠Z := by
  rw [formAll];exact (uPos _).mpr ha

/-- The original accepted induction axiom, after arbitrary packed
numerical grounding, is exactly the original induction template
applied to the masked-grounded body. No alpha-equivalent replacement. -/
theorem acceptedInductionGrounded (d f e:M)(h:VProof d f)(tag:F (G d)=lit 18):
    let x:=sourceField 0 d
    let a:=G (sourceField 1 d)
    let A:=groundExcept a e x
    at1 formHeightPR A≠Z∧ground (G f) e=axiomRaw x A := by
  dsimp only
  have read:=acceptedInductionMachine d f h tag
  dsimp only at read
  let x:=sourceField 0 d
  let a:=G (sourceField 1 d)
  let z:=substN a x zeroN
  let t:=substN a x (succN (varN x))
  have ha:at1 formHeightPR a≠Z:=((vFormIff _).mp read.1).2
  have hz:at1 formHeightPR z≠Z:=formSubHeight _ _ (by rw [zeroN,show (lit 1:M)=S Z from rfl,termZero];exact Equations.nz _) _ ha
  have ht:at1 formHeightPR t≠Z:=formSubHeight _ _ (succVarValid x) _ ha
  have hb:=impValid a t ha ht
  have hs:=allValid x (rawImp a t) hb
  have hc:=allValid x a ha
  refine ⟨groundExceptValid a e x ha _,?_⟩
  have eq:G f=rawImp z (rawImp (rawAll x (rawImp a t)) (rawAll x a)):=read.2.2.2.1
  rw [eq,groundImp z _ e hz (impValid _ _ hs hc),groundImp _ _ e hs hc,
      groundAll x _ e hb,groundAll x a e ha,groundExceptImp a t e x ha ht]
  have zero:ground z e=substN (groundExcept a e x) x zeroN:=by
    unfold z substN
    rw [groundSubstitutionExact a zeroN e x ha (by rw [zeroN,show (lit 1:M)=S Z from rfl,termZero];exact Equations.nz _) read.2.1,
      termGroundZeroLiteral]
  rw [zero,show groundExcept t e x=substN (groundExcept a e x) x (succN (varN x)) from groundExceptSuccSub a e x ha]
  unfold axiomRaw
  rw [inductionBaseInstance,stepAllMExact]

/-- Actual PR source entry on the existing grounded frame. The two
prefix disjunctions are the original literal induction ingress; only
the body is obtained by the exact masked-grounding computation above. -/
def groundedInductionIngressPR :PR 2 :=
  let s:=PR.proj (0:Fin 2)
  let d:=one MP.proofP s
  let x:=one (sourceFieldPR 0) d
  let a:=one second (one (sourceFieldPR 1) d)
  let A:=groundExceptPR a (one MP.envP s) x
  let w:=one GroundedMP.frameEndPR s
  let f:=one second (hd w)
  let inner:=one second (one second f)
  let w1:=two Identity.disjExtendPR f w
  let w2:=two Identity.disjExtendPR inner w1
  node .zero x A (.proj 1) w2

def groundedInductionIngress (s n:M):M:=at2 groundedInductionIngressPR s n

theorem groundedInductionIngressExact (s n:M)(h:VProof (MP.proofM s) (MP.formM s))
    (tag:F (G (MP.proofM s))=lit 18):
    let x:=sourceField 0 (MP.proofM s)
    let A:=groundExcept (G (sourceField 1 (MP.proofM s))) (MP.envM s) x
    groundedInductionIngress s n=nodeM Z x A n (secondPrefix x A (GroundedMP.frameEnd s)) := by
  dsimp only
  have r:=acceptedInductionGrounded (MP.proofM s) (MP.formM s) (MP.envM s) h tag
  dsimp only at r
  unfold groundedInductionIngress groundedInductionIngressPR at2
  simp only [nodeExact,Equations.zero,oneE,twoE,fE,gE,Equations.proj,headE,groundExceptPrinter]
  have eq:=GroundedMP.frameEndExact s
  change nodeM Z (sourceField 0 (MP.proofM s))
    (groundExcept (G (sourceField 1 (MP.proofM s))) (MP.envM s) (sourceField 0 (MP.proofM s))) n
    (Identity.disjExtend (G (G (G (head (GroundedMP.frameEnd s))))) (Identity.disjExtend (G (head (GroundedMP.frameEnd s))) (GroundedMP.frameEnd s)))=_
  rw [eq,headCons,rawPos,sndPair,r.2]
  unfold axiomRaw
  rw [show G (impN (instRaw _ _ Z) (impN (stepAllM _ _) (allN _ _)))=
      pairN (instRaw _ _ Z) (impN (stepAllM _ _) (allN _ _)) from sndPair _ _,sndPair]
  rw [Identity.disjExtendImp,Identity.disjExtendImp]
  rfl

theorem groundedInductionIngressValid (s n:M)(h:VProof (MP.proofM s) (MP.formM s))
    (tag:F (G (MP.proofM s))=lit 18):Valid (groundedInductionIngress s n) := by
  have r:=groundedInductionIngressExact s n h tag
  dsimp only at r;rw [r]
  exact inductionPrefixValid _ _ _ _ (acceptedInductionGrounded _ _ _ h tag).1

#print axioms acceptedInductionGrounded
#print axioms groundedInductionIngressExact
#print axioms groundedInductionIngressValid
end PALogic.Spec.PA.Signed.Induction
