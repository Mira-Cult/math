import OrdinalAnalysisAdaptersGuardedController436
open OrdinalAnalysis OrdinalAnalysis.Adapters
open OrdinalAnalysisAdapters.GuardedTerminal
open scoped OrdinalAnalysisAdapters.GuardedTerminal
example : Provides (profile (k:=2) (by decide)) terminalContract := inferInstance
example : Provides (profile (k:=3) (by decide)) compilationContract := inferInstance
example : Provides (profile (k:=4) (by decide)) certificateContract := inferInstance
example : Provides (profile (k:=5) (by decide)) correspondenceContract := inferInstance
