import OrdinalAnalysisAdaptersPAClockReflection436.GraphFalseReady
import PRALogic.ModelAutomation.BoundedGuard
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.WordIndex Aperture.PRA.Packed.BoundedGuard
open Aperture.Code.BoundedReceiptGuard
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def envCellPR : PR 2:=ltIf (one second (.proj 1))
     (two wordGetDPR (.proj 0) (one first (.proj 1))) .zero (constant 1)
def envBoundPR : PR 2:=two (everyPR envCellPR) (two countCode (.proj 0) (.proj 0)) (pair (.proj 0) (.proj 1))
theorem envCellExact (j e k:M):at2 envCellPR j (pairN e k)=O↔at2 wordGetDPR j e≤ₚk:=by
  unfold envCellPR at2
  have ev:eval (one second (.proj 1)) (push j (push (pairN e k) Fin.elim0))=k:=by
    rw [oneE,Equations.proj,gE];change G (pairN e k)=k;exact sndPair _ _
  have gv:eval (two wordGetDPR (.proj 0) (one first (.proj 1))) (push j (push (pairN e k) Fin.elim0))=at2 wordGetDPR j e:=by
    rw [twoE,oneE,Equations.proj,Equations.proj,fE];change at2 wordGetDPR j (F (pairN e k))=_;rw [fstPair]
  by_cases h:at2 wordGetDPR j e≤ₚk
  · rw [ltIfNo _ _ _ _ _ (by rw [ev,gv];exact h),constE]
    exact ⟨fun _=>h,fun _=>rfl⟩
  · have l:k<ₚat2 wordGetDPR j e:=(leOrLt _ _).resolve_left h
    rw [ltIfYes _ _ _ _ _ (by rw [ev,gv];exact l),Equations.zero]
    exact ⟨fun z=>False.elim (Equations.nz _ z.symm),fun z=>False.elim (h z)⟩

theorem envBoundExact (e k:M):at2 envBoundPR e k=O↔EnvBound e k :=by
  unfold envBoundPR at2
  simp only [twoE,pairE,Equations.proj]
  change every envCellPR (at2 countCode e e) (pairN e k)=O↔_
  rw [←widthE,everyExactModel]
  constructor
  · intro H j
    rcases leOrLt (width e) j with l|l
    · rw [wordGetE];change slot j e≤ₚk;rw [outside l];exact leZ _
    · exact (envCellExact j e k).mp (H j l)
  · intro H j _
    exact (envCellExact j e k).mpr (H j)
theorem envBoundZero (k:M):EnvBound Z k:=by
  intro j
  rw [wordGetE]
  change slot j Z≤ₚk
  rw [outside (by rw [widthNil];exact leZ _)]
  exact leZ _
#print axioms envBoundExact
end PALogic.Spec.PA.Signed.FalsePlan
