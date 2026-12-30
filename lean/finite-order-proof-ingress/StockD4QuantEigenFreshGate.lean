import StockSponsorPRATreeCheck
import StockSponsorPRAAnchoredLineMembership
import StockModelOrderedCat

/-! The actual signed principal universal bounds its opened matrix
in the old numeric Fresh gate. The check uses the retained selected
slot and no separate guess for the binder name. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace StockSponsor.PRA.Delayed.Eigen
open Aperture.PRA
open StockModelOrderedCat (size)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]

theorem roof_all (s a : M) : roofM (eAllM s a) = roofM a := by
  rw [roofM_rec]
  simp (config := {decide := true}) only [eAllM,fieldM_node2_0,fieldM_node2_2,lit_eq_iff,
    ite_false,ite_true]

theorem fresh_on_negative_family (F i s a : M)
    (hit : i <ₚ size F ∧ valAtM i F = sNegM (eAllM s a)) :
    at2 freshOkPR (pairN s (brRoofM F)) (pairN a F) = O := by
  have present := Anchored.original_membership hit.1
  rw [hit.2] at present
  have bound := brRoofM_mem present
  change roofM (fieldM (node1M 18 (eAllM s a)) 1) ≤ₚ brRoofM F at bound
  rw [fieldM_node1_1,roof_all] at bound
  exact (freshOkM_iff ..).mpr ⟨bound,leR _⟩

#print axioms roof_all
#print axioms fresh_on_negative_family
end StockSponsor.PRA.Delayed.Eigen
