import OrdinalAnalysisAdaptersPAClockReflection436.ProperResourceCap
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)
/-- Actual recursive resource cap at an admitted leaf is precisely its
retained resource roster and the source family-specific numerical cap.
The lemma holds on all literal tag-seven codes independently of admission. -/
theorem sourceCoreCap (cap:PR 1)(p:M)(h:at1 tag p=lit 7):
    coreCap cap p=normMax (resourceBound (endM p)) (at1 cap p):=by
  rw [coreCapRaw];unfold capExt
  change (normMax (resourceBound (endM p)) (if at1 tag p=lit 1 then _ else if at1 tag p=lit 2 then _ else if at1 tag p=lit 3 then _ else if at1 tag p=lit 4 then _ else if at1 tag p=lit 5 then _ else if at1 tag p=lit 6 then _ else if at1 tag p=lit 7 then _ else Z))=_
  rw [h,ite_eq_right (nL 7 1 (by decide)),ite_eq_right (nL 7 2 (by decide)),ite_eq_right (nL 7 3 (by decide)),ite_eq_right (nL 7 4 (by decide)),ite_eq_right (nL 7 5 (by decide)),ite_eq_right (nL 7 6 (by decide)),ite_eq_left rfl]
theorem sourceCoreCapBound (cap:PR 1)(p N:M)(h:at1 tag p=lit 7):
    coreCap cap p≤ₚN↔resourceBound (endM p)≤ₚN∧at1 cap p≤ₚN:=by
  rw [sourceCoreCap _ _ h,normMaxLe]
#print axioms sourceCoreCapBound
end PALogic.Spec.PA.Signed.Preproof
