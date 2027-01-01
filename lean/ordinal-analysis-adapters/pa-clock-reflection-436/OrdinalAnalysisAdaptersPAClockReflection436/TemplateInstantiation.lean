import PASigmaReceiptModel436.ReceiptTemplate
import OrdinalAnalysisAdaptersPAModel436.PAFixedInstantiation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.Certificate.NumericalCheck
open PALogic.Spec.PA.NumericSyntax.Model
variable {M:Type} [Ops M] [Aperture.PRA.Model M]

theorem numRawModel (n:M) : at1 numRawPR n=at1 numeralRaw n := by
  apply Aperture.PRA.Model.induction (fun n=>at1 numRawPR n=at1 numeralRaw n) (by pra_matrix)
  · rw [numeralRawZero]
    unfold numRawPR at1
    rw [Equations.recZ,constE]
    exact PALogic.Spec.PA.NumericSyntax.Model.literalPair 1 0
  · intro n ih
    rw [numeralRawSucc]
    unfold numRawPR at1
    rw [Equations.recS,pairE,constE,Equations.proj]
    change pairN (lit 2) (at1 numRawPR n)=_
    rw [ih];rfl

theorem templateCodeModel (n:M) : at1 templateCodePR n=at1 (fixedUniversalForm 0 templatePA) n := by
  unfold at1 fixedUniversalForm instNumeralForm mkSubst
  rw [canonFE,subst,twoE,pairE]
  -- Both sides use the same canonical height computation on the exact raw substitution.
  rw [rawModel,constE,rawLitFormula,rawModel,numeralAtRaw,constE,Equations.proj]
  unfold templateCodePR
  rw [pairE,oneE]
  have rawEq : at1 instanceRawPR n=at2 formSubPR (lit (formCode templatePA)) (pairN Z (at1 numeralRaw n)) := by
    unfold instanceRawPR at1
    rw [twoE,pairE,constE,constE]
    change at2 formSubPR (lit (formCode templatePA)) (pairN Z (at1 numRawPR n))=_
    rw [numRawModel];rfl
  change pairN (at1 formHeightPR (at1 instanceRawPR n)) (at1 instanceRawPR n)=_
  rw [rawEq]
  rfl

theorem targetCodeValid (f:M) : VForm (at1 templateCodePR f) := by
  rw [templateCodeModel]
  unfold fixedUniversalForm instNumeralForm at1
  apply validSubst
  · exact fixedForm templatePA _
  · apply numeralAtValid

#print axioms templateCodeModel
#print axioms targetCodeValid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
