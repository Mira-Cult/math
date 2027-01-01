import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.WOProof
import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.NamedWO
import ArithmeticCalculusL2.Normalization

set_option autoImplicit false
namespace OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
open L2Logic.ACA0.Context
open Aperture.Bridge
open ArithmeticCalculusL2
open ArithmeticCalculusL2.Scoped

theorem legacyWODerives (j:Nat):
    L2Logic.ACA0.Derives (fun _=>False) (legacyWO (towerComparator j)) :=
  namedWODerives j

theorem stockNormalizedWO (j:Nat):
    Nonempty (Typed [] (Named.closedForm (legacyWO (towerComparator j)) (legacyWOFreeSet _))) :=
  Named.closedDerives (legacyWOFreeSet _) (legacyWODerives j)

theorem stockRawWOFromParity (j:Nat)(a:F 0 0)
    (parity:Named.closedForm (legacyWO (towerComparator j)) (legacyWOFreeSet _)=a.normalize):
    Nonempty (Typed [] a):=by
  obtain ⟨p⟩:=stockNormalizedWO j
  rw [parity] at p
  exact ⟨eqvApply (eqvSym (normalizeEquivalent a)) p⟩

#print axioms legacyWODerives
#print axioms stockRawWOFromParity
end OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
