import GradedClocks.Realization.CPS.Simulation
import ParameterFreeReadersPhysical.ConcretePhysicalAdequacy
namespace ParameterFreeReaders.PhysicalPlacement
open Aperture.Pure Aperture.Pure.LazyCPS
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-- Erase the named, explicitly typed intermediate syntax, retaining
delay and opening. Every term here has already eliminated recurrence
and numerical primitive dispatch. -/
def eraseCBV (names : List Nat) : IR→Option LazyCPS.S
  | .var i _=>(findName i names).map LazyCPS.S.var
  | .lam i _ t=>(eraseCBV (i::names) t).map LazyCPS.S.lam
  | .app f a=>do pure (.app (←eraseCBV names f) (←eraseCBV names a))
  | .gen _ t=>(eraseCBV names t).map LazyCPS.S.gen
  | .spec t _=>(eraseCBV names t).map LazyCPS.S.spec
  | .draw=>some .draw
  | _=>none

def churchSource (t : IR) : Option LazyCPS.S := eraseCBV [] ((church t).run (t.maxName+1)).1

theorem gammaCompilerTrace :
    (typedCompiledFast PhysicalGammaReadable.gammaIR).map Sigma.fst =
      (churchSource PhysicalGammaReadable.gammaIR).map (fun t=>code t T.var (.lam .z)) := by rfl

theorem gammaSuccCompilerTrace :
    (typedCompiledFast PhysicalGammaReadable.gammaSuccIR).map Sigma.fst =
      (churchSource PhysicalGammaReadable.gammaSuccIR).map (fun t=>code t T.var (.lam .z)) := by rfl

#print axioms gammaCompilerTrace
#print axioms gammaSuccCompilerTrace
end ParameterFreeReaders.PhysicalPlacement
