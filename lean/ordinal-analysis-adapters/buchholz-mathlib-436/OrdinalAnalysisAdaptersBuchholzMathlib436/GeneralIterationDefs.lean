import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralIndexDefs
set_option autoImplicit false
namespace ClassicalBuchholz.GeneralNumeric
open Aperture.Bridge Aperture.Code Aperture.Batch
open ClassicalBuchholz.GeneralNumeric
/-- Raw comparator, admitted mask, and the distinguished bottom label.
Padding is added exactly once before supplying tag comparison to a collapse. -/
structure IndexPrograms where
  raw : PR 2
  mask : PR 1
  bottom : Nat

def IndexPrograms.padded (x : IndexPrograms) : PR 2 := pad x.raw x.mask

def omegaPrograms : IndexPrograms := ⟨omegaRawCmp,omegaValid,1⟩

def IndexPrograms.prepend (x : IndexPrograms) : IndexPrograms :=
  ⟨prependTopRawCmp x.padded,prependTopValid x.mask x.bottom,encode 1 0⟩

def IndexPrograms.collapse (x : IndexPrograms) : IndexPrograms :=
  ⟨collapsedRawCmp x.padded,collapsedValid x.padded x.mask x.bottom,1⟩

def IndexPrograms.G (x : IndexPrograms) : IndexPrograms := x.prepend.collapse

def iteratePrograms : Nat→IndexPrograms
  | 0=>omegaPrograms
  | n+1=>(iteratePrograms n).G

theorem iterationBottom (n : Nat) : (iteratePrograms n).bottom=1 := by cases n <;> rfl

#print axioms iterationBottom
end ClassicalBuchholz.GeneralNumeric
