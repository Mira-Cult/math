import OrdinalAnalysisAdaptersEditor436.StockEditCoverage
import OrdinalAnalysis.Refutation

/-! Actual, scoped positive edit-coverage and negative residual/measure
witnesses for the same caller-directed selected occurrence interface. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersEditor436.StockEdits
open OrdinalAnalysis Operational Adapters Capability.Reduction

def profileKey (k : Nat) : AdapterKey := ⟨s!"Z_{k}","literal caller-directed Stock edits",none⟩
abbrev EditTarget (k : Nat) := Target (sig k) × Machine (sig k)
def profile {k : Nat} (h : 1<k) : Profile (profileKey k) (EditTarget k) :=
  ⟨target h,machine k⟩
abbrev coverageContract {k : Nat} (X : EditTarget k) :=
  EveryOwedEdit X.1 X.2 selected
abbrev dischargeContract {k : Nat} (X : EditTarget k) :=
  OwedSiteDischarge X.1 X.2 selected unresolved
abbrev decreaseContract {k : Nat} (X : EditTarget k) :=
  OwedEditMeasureDecrease X.1 X.2 selected measure (· < ·)

scoped instance coverageProvides {k : Nat} (h : 1<k) :
    Provides (profile h) coverageContract :=
  provide (profile h) coverageContract (covers h)

scoped instance dischargeRefuted :
    Refutes (profile (k:=2) (by decide)) dischargeContract :=
  refute _ _ notDischarge

scoped instance decreaseRefuted :
    Refutes (profile (k:=2) (by decide)) decreaseContract :=
  refute _ _ notDecrease

#print axioms coverageProvides
#print axioms dischargeRefuted
#print axioms decreaseRefuted
end OrdinalAnalysisAdaptersEditor436.StockEdits
