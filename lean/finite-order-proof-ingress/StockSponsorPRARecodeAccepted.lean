import StockSponsorPRARecodeSchemas
import StockSponsorPRARecodeStructural
import StockSponsorPRARecodeCut
import StockSponsorPRARecodeLogical
import StockSponsorPRARecodeUnfocus
import OriginalSeedRecoder.Transport.PortFill
import PrimitiveDescent.Internal.PRDescentReviewNativeCore

/-!
**Search terms** · Stock arbitrary-model checker transfer | original bare contradiction | support width | native uniformFor falseSeq
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

namespace StockSponsor.PRA.Recode
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair constant eqIf)
open Aperture.PRA
open Aperture.PRA.Finite
open Aperture.PRA.Finite.Printer (nodeN)
open StockModelSourceGrammar (Parsed)
open StockIndexedUnifiedPRArithmetic (field)
variable {M : Type} [Ops M] [Model M]

open Checker
open StockModelCutInference (seqM)
open StockSponsorOriginalRawProof (provesPR)
open StockOriginalLaunchIngress (width emptyCtx exact_width empty_zero empty_succ three_le_width)
open StockD4OldRootSigned (sourceEqM goal_shape)
open Aperture.Graded.PrimitiveDescent
open StockIndexedSourcePRSupportRoot (levelPR)
open DescentReview (zo)
open DescentReview.Native (falseSeq)

/-- All inversion lemmas have the same statement, including at the two
eigenrules whose premises use a different context. -/
theorem allRules (j : Nat) (b : j < 29) : Rule (M:=M) j := by
  rcases cases29 j b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact identity
  · exact bottom
  · exact weakenL
  · exact weakenR
  · exact contractL
  · exact contractR
  · exact unfocusL
  · exact unfocusR
  · exact cut
  · exact negLeft
  · exact negRight
  · exact impLeft
  · exact impRight
  · exact andLeftOne
  · exact andLeftTwo
  · exact andRight
  · exact orLeft
  · exact orRightOne
  · exact orRightTwo
  · exact allLeft
  · exact allRight
  · exact exRight
  · exact exLeft
  · exact comprehensionRule
  · exact extensionRule
  · exact inductionRule
  · exact refl
  · exact equalitySubst
  · exact arithmetic

theorem inferCorrect (p c : M) : Correct p c := preserveBy allRules p c

def gradePR : PR 1 := one Aperture.Code.pred (one Aperture.Code.pred levelPR)
def inputPR : PR 1 := pair gradePR proofPR

theorem inputAt (p : M) : at1 inputPR p = pairN (at1 gradePR p) (pf p) := pairE ..

theorem gradeWidth (p : M) : S (S (at1 gradePR p)) = width p := by
  have low := three_le_width p
  have nz : width p ≠ Z := fun e => noSuccZ (lit 2) (e ▸ low)
  have small : (lit 2 : M) ≤ₚ Aperture.PRA.P (width p) := by
    apply lePred
    rw [pos nz]; exact low
  have nz' : Aperture.PRA.P (width p) ≠ Z := fun e => noSuccZ (lit 1) (e ▸ small)
  have eq : at1 gradePR p = Aperture.PRA.P (Aperture.PRA.P (width p)) := by
    unfold at1 gradePR
    rw [oneE,oneE,predE,predE]
    rfl
  rw [eq,pos nz',pos nz]

theorem initial (n : M) : initEnv n = env (emptyCtx n) := by
  have eq : ∀ j : M, zeroes j = emptyCtx j := by
    apply Model.induction
    · unfold zeroes emptyCtx; pra_matrix
    · rw [zeroesZ,empty_zero]
    intro j h
    rw [zeroesS,empty_succ,h]
  change pairN n (zeroes n) = pairN (at1 StockIndexedUnifiedPRRawRoles.lenPR (emptyCtx n)) (emptyCtx n)
  rw [eq,exact_width]

theorem falseLiteral : fm (sourceEqM : M) = lit (Walk.form zo) := by
  have e : (sourceEqM : M) = Delayed.Template.fmWord zo := by
    unfold sourceEqM at1 StockSponsorOriginalRawProof.equation StockSponsorOriginalRawProof.zeroTerm
      StockSponsorOriginalRawProof.oneTerm StockSponsorOriginalRawProof.constructor
    simp only [StockSponsorOriginalRawProof.packed,StockWordFields.push_model,incE,pairE,constE,
      Equations.zero]
    rfl
  rw [e,formLit]

theorem nativeAccept (p : M) (ok : at1 provesPR p = O) :
    at1 (DescentReview.Q.uniformFor falseSeq) (at1 inputPR p) = O := by
  have parsed : Parsed .proof p := ((provesPR_iff p).mp ok).1
  obtain ⟨a,b⟩ := StockModelSourceAdmission.accepted_inference p ok
  have out : raw p (emptyCtx (width p)) = seqM Z (consN sourceEqM Z) :=
    Equations.inj _ _ (a.trans (goal_shape p))
  rw [inputAt,falseSeq,Adapter.check01,fstPair,sndPair,gradeWidth,initial]
  refine ⟨nativeShape _ parsed,?_⟩
  rw [inferCorrect _ _ parsed b,out,seqAt,sideCons,sideZ,falseLiteral]
  rfl

#print axioms allRules
#print axioms inferCorrect
#print axioms gradeWidth
#print axioms nativeAccept
end StockSponsor.PRA.Recode
