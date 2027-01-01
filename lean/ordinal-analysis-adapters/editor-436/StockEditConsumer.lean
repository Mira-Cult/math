import OrdinalAnalysisAdaptersEditor436
open OrdinalAnalysis OrdinalAnalysis.Adapters
open OrdinalAnalysisAdaptersEditor436.StockEdits
open scoped OrdinalAnalysisAdaptersEditor436.StockEdits
example : Provides (profile (k:=3) (by decide)) coverageContract := inferInstance
example : Refutes (profile (k:=2) (by decide)) dischargeContract := inferInstance
example : Refutes (profile (k:=2) (by decide)) decreaseContract := inferInstance
