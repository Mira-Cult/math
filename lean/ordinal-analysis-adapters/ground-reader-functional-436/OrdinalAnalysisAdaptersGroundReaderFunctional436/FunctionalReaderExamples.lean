import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalReaderProfiles
set_option autoImplicit false
open Ground.Elementary.Functional.ReaderProfiles OrdinalAnalysis.Adapters
open scoped Ground.Elementary.Functional.ReaderProfiles
example : Provides rcaProfile CompilerDictionary := inferInstance
example : Provides wklProfile CompilerDictionary := inferInstance
example (p : Ground.Source.Input) :
    (compile rcaProfile p).isSome=true ↔ Ground.Source.accepted false p :=
  compile_exact rcaProfile p
example (p : Ground.Source.Input) :
    (compile wklProfile p).isSome=true ↔ Ground.Source.accepted true p :=
  compile_exact wklProfile p
-- Actual code generation for the rejection path of both dictionary values.
def rejectedSource : Ground.Source.Input := (.zero,.extra (.eq .zero .zero))
#eval (compile rcaProfile rejectedSource).isSome
#eval (compile wklProfile rejectedSource).isSome
