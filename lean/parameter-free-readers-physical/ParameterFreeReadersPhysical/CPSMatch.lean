import GradedClocks.Realization.CPS.Simulation
import ParameterFreeReadersPhysical.ConcretePhysicalAdequacy
import ParameterFreeReadersPhysical.ChurchErase
namespace ParameterFreeReaders.PhysicalPlacement
open Aperture.Pure Aperture.Pure.LazyCPS
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem gammaCompilerTrace :
    (typedCompiledFast PhysicalGammaReadable.gammaIR).map Sigma.fst =
      (churchSource PhysicalGammaReadable.gammaIR).map (fun t=>code t T.var (.lam .z)) := by rfl

theorem gammaSuccCompilerTrace :
    (typedCompiledFast PhysicalGammaReadable.gammaSuccIR).map Sigma.fst =
      (churchSource PhysicalGammaReadable.gammaSuccIR).map (fun t=>code t T.var (.lam .z)) := by rfl

#print axioms gammaCompilerTrace
#print axioms gammaSuccCompilerTrace
end ParameterFreeReaders.PhysicalPlacement
