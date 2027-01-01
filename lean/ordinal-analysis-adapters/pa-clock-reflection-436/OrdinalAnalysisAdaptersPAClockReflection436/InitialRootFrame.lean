import OrdinalAnalysisAdaptersPAClockReflection436.InitialAbsentRange
import OrdinalAnalysisAdaptersPAClockReflection436.SourceCrossBudget
import OrdinalAnalysisAdaptersPAClockReflection436.GroundedMPSourceTemplate
import OrdinalAnalysisAdaptersPAClockReflection436.ReflectedProofPrinter
import OrdinalAnalysisAdaptersPAClockReflection436.ReceiptGoalEntry
import OrdinalAnalysisAdaptersPAClockReflection436.ForwardControlledBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Preproof.InitialSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model
open OrdinalAnalysis.PAReflection
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

def qFormPR:PR 1:=first
def qCertPR:PR 1:=one first second
def qSyntaxPR:PR 1:=one first (one second second)
def qIndexPR:PR 1:=one second (one second second)

theorem inputFields (f c s n:M):
    at1 qFormPR (sourceInput f c s n)=f∧at1 qCertPR (sourceInput f c s n)=c∧
      at1 qSyntaxPR (sourceInput f c s n)=s∧at1 qIndexPR (sourceInput f c s n)=n:=by
  unfold qFormPR qCertPR qSyntaxPR qIndexPR sourceInput at1
  simp only [oneE,fE,gE,Equations.proj]
  change F (pairN f (pairN c (pairN s n)))=f ∧ F (G (pairN f (pairN c (pairN s n))))=c ∧
    F (G (G (pairN f (pairN c (pairN s n)))))=s ∧ G (G (G (pairN f (pairN c (pairN s n)))))=n
  simp only [fstPair,sndPair,and_self]

/-- Use the exact original reflected proof printer, and keep its
actual numerical proof-code bound rather than a host syntax measure. -/
def printedProofPR (d:FamilySourceData):PR 1:=reflectedProofProgram d qFormPR qCertPR qSyntaxPR
def printedProof (d:FamilySourceData)(q:M):M:=at1 (printedProofPR d) q
def proofBudgetPR (d:FamilySourceData):PR 1:=one second (printedProofPR d)
def proofBudget (d:FamilySourceData)(q:M):M:=at1 (proofBudgetPR d) q

theorem proofBudgetExact (d:FamilySourceData)(q:M):proofBudget d q=G (printedProof d q):=by
  unfold proofBudget proofBudgetPR at1;rw [oneE,gE];rfl

theorem printedProofValid (d:FamilySourceData)(hd:d.Valid)(f c s n:M)
    (hs:at3 syntaxPR f Z s=O)(hf:at1 freeOnlyPR (G f)=O)(hc:VProof c (at1 sentencePR f)):
    VProof (printedProof d (sourceInput f c s n)) (at1 templateCodePR f):=by
  let q:=sourceInput f c s n
  have inp:=inputFields f c s n
  have h:=reflectedProofProgramValid d qFormPR qCertPR qSyntaxPR (push q Fin.elim0) hd
  change VProof (at1 (printedProofPR d) q) (at1 templateCodePR f)
  change (at3 syntaxPR (at1 qFormPR q) Z (at1 qSyntaxPR q)=O→
    at1 freeOnlyPR (G (at1 qFormPR q))=O→VProof (at1 qCertPR q) (at1 sentencePR (at1 qFormPR q))→
    VProof (at1 (printedProofPR d) q) (at1 templateCodePR (at1 qFormPR q))) at h
  rw [inp.1,inp.2.1,inp.2.2.1] at h
  exact h hs hf hc

def sideBoundPR (d:FamilySourceData)(extra:PR 1):PR 1:=
  normMaxPR (crossBudgetPR (proofBudgetPR d))
    (normMaxPR qFormPR (normMaxPR qIndexPR (normMaxPR extra (constant 1))))
def sideBound (d:FamilySourceData)(extra:PR 1)(q:M):M:=at1 (sideBoundPR d extra) q

theorem sideBoundExact (d:FamilySourceData)(extra:PR 1)(q:M):
    sideBound d extra q=normMax (crossBudget (proofBudget d q))
      (normMax (at1 qFormPR q) (normMax (at1 qIndexPR q) (normMax (at1 extra q) O))) :=by
  unfold sideBound sideBoundPR at1
  simp only [normMaxExact,crossBudgetExact,constE];rfl

theorem sideBounds (d:FamilySourceData)(extra:PR 1)(q:M):
    crossBudget (proofBudget d q)≤ₚsideBound d extra q∧at1 qFormPR q≤ₚsideBound d extra q∧
    at1 qIndexPR q≤ₚsideBound d extra q∧at1 extra q≤ₚsideBound d extra q∧O≤ₚsideBound d extra q:=by
  have h:sideBound d extra q≤ₚsideBound d extra q:=leR _
  nth_rewrite 1 [sideBoundExact] at h
  rwa [normMaxLe,normMaxLe,normMaxLe,normMaxLe] at h

def initialFramePR (d:FamilySourceData)(extra:PR 1):PR 1:=
  MP.frame (printedProofPR d) (one templateCodePR qFormPR) .zero (one absentRangePR (sideBoundPR d extra))
def initialFrame (d:FamilySourceData)(extra:PR 1)(q:M):M:=at1 (initialFramePR d extra) q

theorem initialFrameExact (d:FamilySourceData)(extra:PR 1)(q:M):
    initialFrame d extra q=MP.frameM (printedProof d q) (at1 templateCodePR (at1 qFormPR q)) Z (absentRangeM (sideBound d extra q)):=by
  unfold initialFrame initialFramePR at1
  simp only [MP.frameExact,oneE,Equations.zero];rfl

theorem initialFrameFields (d:FamilySourceData)(extra:PR 1)(q:M):
    let p:=initialFrame d extra q
    MP.proofM p=printedProof d q∧MP.formM p=at1 templateCodePR (at1 qFormPR q)∧
    MP.envM p=Z∧MP.sideM p=absentRangeM (sideBound d extra q):=by
  dsimp only
  rw [initialFrameExact];exact MP.frameFields _ _ _ _

/-- After numerical substitution of the only free variable, the real
receipt-family target is closed. Grounding the frame does not change it. -/
theorem initialGroundTarget (f:M):ground (G (at1 templateCodePR f)) Z=G (at1 templateCodePR f):=by
  have ht:at1 formHeightPR (G (at1 templateCodePR f))≠Z:=by
    rw [goalInstance]
    exact groundRangeValid _ _ (fixedHeight _) _
  apply groundClosedIdentity _ _ ht
  intro j
  rw [goalInstance]
  exact groundClosed _ _ j (fixedHeight _)

theorem initialFrameEnd (d:FamilySourceData)(extra:PR 1)(q:M):
    GroundedMP.frameEnd (initialFrame d extra q)=consN (goalStart (at1 qFormPR q)) (absentRangeM (sideBound d extra q)):=by
  rw [GroundedMP.frameEndExact]
  have f:=initialFrameFields d extra q
  rw [f.2.1,f.2.2.1,f.2.2.2,initialGroundTarget]
  rfl

theorem initialFrameGuardData (d:FamilySourceData)(extra:PR 1)(hd:d.Valid)(f c s n:M)
    (hs:at3 syntaxPR f Z s=O)(hf:at1 freeOnlyPR (G f)=O)(hc:VProof c (at1 sentencePR f)):
    let q:=sourceInput f c s n
    let p:=initialFrame d extra q
    let D:=proofBudget d q
    VProof (MP.proofM p) (MP.formM p)∧G (MP.proofM p)≤ₚD∧
    member (pairN (lit 3) (crossBudget D)) (GroundedMP.frameEnd p)∧
    member (pairN (lit 3) Z) (GroundedMP.frameEnd p):=by
  dsimp only
  have flds:=initialFrameFields d extra (sourceInput f c s n)
  rw [flds.1,flds.2.1,(inputFields f c s n).1,proofBudgetExact]
  refine ⟨printedProofValid _ hd _ _ _ _ hs hf hc,leR _,?_⟩
  have a:=sideBounds d extra (sourceInput f c s n)
  rw [initialFrameEnd]
  have ab:=a.1
  rw [proofBudgetExact] at ab
  exact ⟨memberTail _ _ _ (absentRangeMember _ _ ab),
    memberTail _ _ _ (absentRangeMember _ _ (leZ _))⟩

#print axioms printedProofValid
#print axioms initialFrameEnd
#print axioms initialFrameGuardData
end PALogic.Spec.PA.Signed.Preproof.InitialSource
