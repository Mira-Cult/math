import OrdinalAnalysisAdaptersPAClockReflection436.ArithmeticProperGuard
import OrdinalAnalysisAdaptersPAClockReflection436.ArithmeticProperViews
import OrdinalAnalysisAdaptersPAClockReflection436.ProperSourceLeafFields
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Arithmetic.Proper
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Arithmetic PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
local notation "oneOrd" => consN (Z:M) Z

def frameEntryPR:PR 1:=arithmeticSourceStart MP.formP MP.envP MP.sideP
def frameEntry (s:M):M:=at1 frameEntryPR s

theorem frameEntryExact (s:M):
    frameEntry s=arithNodeM (rawPos (ground (G (MP.formM s)) (MP.envM s))) (GroundedMP.frameEnd s):=by
  unfold frameEntry frameEntryPR arithmeticSourceStart arithNode Identity.prepend positivePR at1
  simp only [pairE,incE,Equations.zero,groundPrinter,oneE,gE]
  change arithNodeM _ (consN (rawPos (ground (G (MP.formM s)) (MP.envM s))) (MP.sideM s))=_
  rw [GroundedMP.frameEndExact];rfl

theorem frameEntryEnd (s:M):arithSeq (frameEntry s)=GroundedMP.frameEnd s:=by rw [frameEntryExact,arithSeq,arithNodeM,sndPair]

theorem frameEntryGuard (s:M)(h:VProof (MP.proofM s) (MP.formM s))
    (tag:F (G (MP.proofM s))=lit 8∨F (G (MP.proofM s))=lit 10∨F (G (MP.proofM s))=lit 11∨F (G (MP.proofM s))=lit 12∨F (G (MP.proofM s))=lit 13∨F (G (MP.proofM s))=lit 14∨F (G (MP.proofM s))=lit 15∨F (G (MP.proofM s))=lit 16∨F (G (MP.proofM s))=lit 17):
    Guard (frameEntry s):=
  entryGuard MP.proofP MP.formP MP.envP MP.sideP (push s Fin.elim0) h tag

theorem frameEntryCount (s:M)(h:VProof (MP.proofM s) (MP.formM s)):
    arithCount (frameEntry s)=at1 logicalSizePR (G (MP.formM s)):=
  entryCount MP.formP MP.envP MP.sideP (push s Fin.elim0) ((vFormIff _).mp (proofRead h).2.2).2

/-- Same-sequent access step, with original source frame rank paid
down to the finite initial arithmetic state. -/
def entryReceiptPR :PR 1:=
  let m:=one NormalizedMP.coeffPR (pair (constant 3) (.proj 0))
  NormalizedIdentity.at4Expr SmallRank.receiptPR m .zero .zero
    (triplePR (one arithCountPR frameEntryPR))
def entryReceipt (s:M):M:=at1 entryReceiptPR s
theorem entryReceiptExact (s:M):entryReceipt s=
  SmallRank.receipt (S (MP.twice (F (MP.proofM s)))) Z Z (triple (arithCount (frameEntry s))):=by
  unfold entryReceipt entryReceiptPR at1
  simp only [NormalizedIdentity.at4ExprExact,oneE,pairE,constE,Equations.proj,Equations.zero,tripleExact]
  change SmallRank.receipt (NormalizedMP.coeff (pairN (lit 3) s)) Z Z (triple (arithCount (frameEntry s)))=_
  rw [NormalizedMP.coeff3]

theorem entryPaid (s k:M)(bound:triple (arithCount (frameEntry s))≤ₚk):
    ReceiptInfo (entryReceipt s) (at1 SourceLeaf.frameRankPR s)
      (appendM (at1 rankPR (frameEntry s)) oneOrd) k:=by
  rw [entryReceiptExact,SourceLeaf.frameRankExact,scaledRankExact,rankExact,scaledRankExact,rankFiniteSucc]
  have z:triple (Z:M)=Z:=by unfold triple;rw [addZ,addZ]
  rw [z]
  exact receiptInfo _ _ _ _ _ (.inl (leSucc (leZ _))) (fun _=>bound)

theorem frameEntryCap (s:M):at1 capPR (frameEntry s)=resourceBound (GroundedMP.frameEnd s):=by
  rw [capExact,frameEntryEnd]

#print axioms frameEntryGuard
#print axioms frameEntryCount
#print axioms entryPaid
end PALogic.Spec.PA.Signed.Arithmetic.Proper
