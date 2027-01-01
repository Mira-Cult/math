import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalActualRCACalibration
import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalActualWKLCalibration
import OrdinalAnalysis.Adapters
/-! Selected literal source adapters, with actual compiler dictionaries.
These profiles carry no unproved weak-base, raw-proof reification or
full-language normalization claim. -/
set_option autoImplicit false
namespace Ground.Elementary.Functional.ReaderProfiles
open OrdinalAnalysis.Adapters

def sourceTarget (wkl : Bool) :
    CompilationTarget Ground.Source.Input (fun _=>Ground.Source.Program) :=
  ⟨Ground.Source.accepted wkl,Ground.Source.valid wkl⟩

def rcaProfile : Profile ⟨"RCA₀","literal Hilbert-to-ground-reader",none⟩
    (CompilationTarget Ground.Source.Input (fun _=>Ground.Source.Program)) := ⟨sourceTarget false⟩
def wklProfile : Profile ⟨"WKL₀","literal Hilbert-to-ground-reader",none⟩
    (CompilationTarget Ground.Source.Input (fun _=>Ground.Source.Program)) := ⟨sourceTarget true⟩

def rcaCompilerDictionary : CompilerDictionary rcaProfile.target := actualRCACompiler
def wklCompilerDictionary : CompilerDictionary wklProfile.target := actualWKLCompiler

scoped instance rcaProvides : Provides rcaProfile CompilerDictionary :=
  provide rcaProfile CompilerDictionary rcaCompilerDictionary
scoped instance wklProvides : Provides wklProfile CompilerDictionary :=
  provide wklProfile CompilerDictionary wklCompilerDictionary

theorem rcaExact (i : Ground.Source.Input) :
    (OrdinalAnalysis.Adapters.compile rcaProfile i).isSome=true ↔ Ground.Source.accepted false i :=
  OrdinalAnalysis.Adapters.compile_exact rcaProfile i

theorem wklExact (i : Ground.Source.Input) :
    (OrdinalAnalysis.Adapters.compile wklProfile i).isSome=true ↔ Ground.Source.accepted true i :=
  OrdinalAnalysis.Adapters.compile_exact wklProfile i

example (i : Ground.Source.Input) : OrdinalAnalysis.Adapters.compile rcaProfile i=
    compileExplicit rcaCompilerDictionary i := rfl
example (i : Ground.Source.Input) : OrdinalAnalysis.Adapters.compile wklProfile i=
    compileExplicit wklCompilerDictionary i := rfl

#print axioms rcaCompilerDictionary
#print axioms wklCompilerDictionary
end Ground.Elementary.Functional.ReaderProfiles
