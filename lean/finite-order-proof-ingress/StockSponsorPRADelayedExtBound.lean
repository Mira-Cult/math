import StockSponsorPRADelayedExtShell
import StockD4QuantEigenFreshGate

/-! Source-only: the actual owned negative principal formulas provide
both Ext fresh bounds; the retained rightF ordering also supplies the
precise positive diagonal and negative extensional equality. No caller
chooses the eigen names. The inner diagonal proof remains separate. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed.ExtShell
open Aperture.PRA
open StockSponsor.PRA.Delayed.Eigen (roof_all)
variable {M : Type} [Ops M] [Model M]

private theorem ownsAtHead (v C : M) : memM v (consN v C) = O := by
  rw [memM_cons,ite_eq_left rfl]

theorem roofOfOwned {s a C : M} (owned : memM (sNegM (eAllM s a)) C = O) :
    roofM a ≤ₚ brRoofM C := by
  have bound := brRoofM_mem owned
  change roofM (fieldM (node1M 18 (eAllM s a)) 1) ≤ₚ brRoofM C at bound
  rw [fieldM_node1_1,roof_all] at bound
  exact bound

theorem exactInnerSigns (dg eq C : M) :
    memM (sPosM dg) (rightFM dg eq C) = O ∧
    memM (sNegM eq) (rightFM dg eq C) = O := by
  unfold rightFM
  exact ⟨memM_cons_tail (ownsAtHead _ _),ownsAtHead _ _⟩

theorem rightKeeps {x a b C : M} (old : memM x C = O) :
    memM x (rightFM a b C) = O := by
  unfold rightFM
  exact memM_cons_tail (memM_cons_tail (memM_cons_tail (memM_cons_tail old)))

theorem shellOwned {s rawX yy gx gy dg eq C p : M}
    (owned : memM (sNegM (eAllM s rawX)) C = O)
    (first : plugM (ePM s (brRoofM C)) Z rawX = arrM gx (eAllM s yy))
    (second : plugM (ePM s (brRoofM (afterX s yy gx C))) Z yy = arrM gy (arrM dg eq))
    (finish : treeCheckM p (rightFM dg eq (afterY gy dg eq (afterX s yy gx C))) = O) :
    treeCheckM (shell s rawX yy gx gy dg eq C p) C = O := by
  have ownedSecond : memM (sNegM (eAllM s yy)) (afterX s yy gx C) = O := by
    unfold afterX rightFM
    exact ownsAtHead _ _
  exact shellExact owned first second (roofOfOwned owned) (roofOfOwned ownedSecond) finish

#print axioms exactInnerSigns
#print axioms rightKeeps
#print axioms shellOwned
end StockSponsor.PRA.Delayed.ExtShell
