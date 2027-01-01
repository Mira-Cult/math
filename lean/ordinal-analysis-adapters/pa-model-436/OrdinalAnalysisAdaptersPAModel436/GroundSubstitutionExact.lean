import OrdinalAnalysisAdaptersPAModel436.TermGroundingRange
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.NumericSyntax
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] formHeightPR formSubPR termHeightPR termSubPR freePR varPR numeralRaw wordGetDPR safePR

theorem groundRangeStableAbsent (a e b:M)(ha:at1 formHeightPR a≠Z)
    (hf:∀ z:M,b≤ₚz→at2 freePR a z=Z):∀ j:M,groundRange (b⊕ₚj) a e=groundRange b a e:=by
  apply Aperture.PRA.Model.induction (fun j:M=>groundRange (b⊕ₚj) a e=groundRange b a e) (by pra_matrix)
  · rw [addZ]
  · intro j ih;rw [addS,groundRangeSucc,ih]
    exact formSubAbsent _ _ _ (groundRangeValid a e ha b) (groundRangeFreePreserved a e _ ha (hf _ (leParts _ _)) b)

/-- Exact raw syntax, not merely alpha-equivalence: grounding a capture-safe
source instance is the original grounded body with its grounded term
inserted at the nominated variable. -/
theorem groundSubstitutionExact (a t e x:M)(ha:at1 formHeightPR a≠Z)(ht:at1 termHeightPR t≠Z)
    (hs:at2 safePR a (pairN x t)≠Z):
    ground (at2 formSubPR a (pairN x t)) e=
      at2 formSubPR (groundExcept a e x) (pairN x (groundTerm t e)):=by
  let b:=S (a⊕ₚt)
  let p:=at2 formSubPR a (pairN x t)
  have hp:at1 formHeightPR p≠Z:=formSubHeight _ _ ht _ ha
  have ab:a<ₚb:=leSucc (leParts _ _)
  have tb:t<ₚb:=leSucc (leParts' _ _)
  have hfar:∀ z:M,b≤ₚz→at2 freePR p z=Z:=by
    intro z h
    exact formFreePreserved x t z (termFreeAbove z t (leTrans tb h) ht) a ha (formFreeAbove z a (leTrans ab h) ha)
  have hlong:=groundRangeStableAbsent p e b hp hfar (S p)
  have hs':p<ₚb⊕ₚS p:=leParts' _ _
  rw [groundRangeAt _ _ _ hp hs'] at hlong
  rw [hlong,groundSubstitutionRange a t e x ha ht hs b,groundExceptAt _ _ _ _ ha ab,termGroundAt _ _ _ ht tb]

#print axioms groundSubstitutionExact
end PALogic.Spec.PA.NumericSyntax.Model
