import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.WOStock
import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.WOParity

/-! Actual accepted original Stock arithmetic-comprehension proofs of
WO for the cofinal finite towers. The calculus is exactly the
deployed checker and independent arithmetic gate. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
open Aperture.Bridge Z3Source ArithmeticCalculusL2

theorem towerLegacyChecked (j:Nat):
    Nonempty (Checked [0,0] [] [WO (Aperture.Formula.formula (towerComparator j))]) :=
  Named.legacyWORawDerives _ (legacyWODerives j)

theorem towerLegacyAdmitted (j:Nat):
    ∃ pf:Pf, ArithmeticCalculusL2.Scoped.Aca.ACA pf ∧
      infer Ctx.z2 pf=some ⟨[],[WO (Aperture.Formula.formula (towerComparator j))]⟩:=by
  obtain ⟨c⟩:=towerLegacyChecked j
  exact ⟨c.proof,c.arithmetic,c.checked⟩

#print axioms towerLegacyAdmitted
end OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
