import StockOriginalLaunchIngress
import SourceProofTransport.Sponsor.StockSponsorRoster

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelSourceAdmission
open Bridge Code
open StockWordFields (field_model const_model)
open StockIndexedSourcePRInferRoot (wholeInfer)
open StockSponsor.Static (rootWord contextAt proofAt admission fromProof)
open StockSponsorOriginalRawProof (provesPR admitPR goalPR)
open StockOriginalLaunchIngress (root emptyCtx width actual_root)
variable {M : Type} [Ops M] [Model M]

def repack : PR 1 := (rootWord contextAt proofAt).pr

theorem root_repack (p : M) : at1 repack (root p) = root p := by
  let v := push (root p) Fin.elim0
  change eval repack v = _
  change eval (consCode (StockIndexedUnifiedPRArithmetic.field (.proj 0) 0)
    (consCode (StockIndexedUnifiedPRArithmetic.field (.proj 0) 1) (constant 0))) v = _
  have v0 : v 0 = root p := rfl
  unfold consCode
  rw [incE,pairE,field_model,Equations.proj,v0,incE,pairE,field_model,Equations.proj,v0]
  have h0 : StockWordFields.nth (root p) 0 = emptyCtx (width p) := headCons _ _
  have h1 : StockWordFields.nth (root p) 1 = p := by
    unfold root
    simp [StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]
  have z : eval (constant 0 : PR 1) v = Z := by
    change eval (.zero : PR 1) v = Z
    rw [Equations.zero]
  rw [h0,h1,z]
  rfl

theorem admission_eval (p : M) :
    at1 admitPR p = cond (at1 wholeInfer (root p)) Z (S (at1 wholeInfer (root p))) := by
  let a := push p Fin.elim0
  have b0 : a 0 = p := rfl
  change eval admitPR a = _
  unfold admitPR fromProof
  rw [oneE]
  change at1 admission.out.pr (at1 StockIndexedSourcePRSupportRoot.supportRoot p) = _
  rw [actual_root]
  let v := push (root p) Fin.elim0
  change eval admission.out.pr v = _
  let x := one wholeInfer repack
  change eval (chooseZero x (constant 0) (inc x)) v = _
  have ex : eval x v = at1 wholeInfer (root p) := by
    unfold x
    rw [oneE]
    change at1 wholeInfer (at1 repack (root p)) = _
    rw [root_repack]
  have zz : eval (constant 0 : PR 1) v = Z := by
    change eval (.zero : PR 1) v = Z
    rw [Equations.zero]
  rw [chooseE,incE,ex,zz]

/-- The actual root inference machine, not a certified-host output used
as an oracle, computes the exact raw contradiction packet. -/
theorem accepted_inference (p : M) (ok : at1 provesPR p = O) :
    S (at1 wholeInfer (root p)) = at1 goalPR p ∧ at1 wholeInfer (root p) ≠ Z := by
  have h := (StockSponsor.PRA.provesPR_iff p).mp ok
  have nz := StockSponsor.PRA.provesPR_admit_ne_zero ok
  rw [admission_eval] at nz
  have e : at1 wholeInfer (root p) ≠ Z := by
    intro z
    rw [z,condZ] at nz
    exact nz rfl
  have q := h.2
  rw [admission_eval,condNZ e] at q
  exact ⟨q,e⟩

#print axioms accepted_inference
end Aperture.PRA.StockModelSourceAdmission

