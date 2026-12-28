import GradedClocks.SourceCompiler

/-! Concrete original source proof tests. These invoke the actual existing
derive/close and proof-to-reader budget theorems, not stand-ins for them. -/
namespace GradedClocks.Tests.SourceCompiler
open ArithmeticCalculus
open GradedClocks.Source

def realPhi : Fm := .eqN (.var 0) .zero
def realProof : ClosedDerivation 2 (compFormula .nat realPhi) :=
  ⟨.comp .nat realPhi, by decide⟩
def classPhi : Fm := .all .cls (.imp (.memR 0 0) (.memR 0 0))
def classProof : ClosedDerivation 3 (compFormula .real classPhi) :=
  ⟨.comp .real classPhi, by decide⟩

def realCompiled := compileClosed realProof
def classCompiled := compileClosed classProof
def classOpen := compileOpen classProof.admission

theorem realSafe : Aperture.Tier.Native.Ask.simple realCompiled.typed = true :=
  realCompiled.simple

theorem classSafe : Aperture.Tier.Native.Ask.simple classCompiled.typed = true :=
  classCompiled.simple

#check realCompiled.typed
#check classCompiled.typed
#check classOpen.typed
#check classCompiled.sound

#print axioms realSafe
#print axioms classSafe
end GradedClocks.Tests.SourceCompiler
