import StockSponsorPRARecodeImage

/-!
**Search terms** · Zω | calibrated graph-clock descent | Wide.literal | certifiedPR | arbitrary-model transport | Derives plain []
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

namespace StockSponsor.PRA.Recode
open Aperture.PRA
variable {M : Type} [Ops M] [Model M]

open Aperture.PRA.Object (Tm Fm plain complete)
open StockSponsor.PRA.Object (descent_model)
open StockSponsorOriginalRawProof (provesPR)
open StockSponsorSeedDomain (certifiedPR lessPR)

/-- Exact transfer on the certified trajectory at *any* two indices.
Each comparator is analysed separately. Only the old one reads a wallet. -/
theorem imageOrder (p j i : M) (ok : at1 provesPR p = O) :
    at2 Aperture.Graded.Wide.literal
      (at1 image (at2 certifiedPR p j)) (at1 image (at2 certifiedPR p i)) = O ↔
    at2 lessPR (at2 certifiedPR p j) (at2 certifiedPR p i) = O := by
  rw [imageEq _ _ ok,imageEq _ _ ok,graphOrder _ _ _ ok,exact_order_M _ _ _ ok]
  refine ⟨fun lt => ⟨lt,?_⟩,And.left⟩
  rcases casesZS j with rfl|⟨k,rfl⟩
  · exact False.elim (noSuccZ _ lt)
  exact (exact_residual_M p k ok).mp (descent_model p k ok)

/-- Transport the original theorem without changing its source predicate. -/
theorem descentModel (p n : M) (ok : at1 provesPR p = O) :
    at2 Aperture.Graded.Wide.literal
      (at1 image (at2 certifiedPR p (S n))) (at1 image (at2 certifiedPR p n)) = O :=
  (imageOrder p (S n) n ok).mpr (descent_model p n ok)

/-- Universal valuation convention: variable 0 is the bare original proof p
and variable 1 is the stage n. The target uses the literal rootless order
on calibrated graph histories. No additional object axiom or context. -/
theorem descent : Aperture.PRA.Object.Derives plain []
    (Fm.imp (.eq (.one provesPR (.var 0)) (.succ .zero))
      (.eq (.two Aperture.Graded.Wide.literal
        (.one image (.two certifiedPR (.var 0) (.succ (.var 1))))
        (.one image (.two certifiedPR (.var 0) (.var 1)))) (.succ .zero))) := by
  apply complete
  intro U _ _ _ ν _
  simp only [Fm.holds,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  exact descentModel (ν 0) (ν 1)

#print axioms imageOrder
#print axioms descentModel
#print axioms descent
end StockSponsor.PRA.Recode
