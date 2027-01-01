import ParameterFreeReadersPhysical.ModeInference
import ParameterFreeReadersPhysical.GammaInput

namespace PhysicalGammaMode
open ParameterFreeReaders.PhysicalPlacement Aperture.Graded.Port
open Aperture.Graded.ParametricRealize
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem gammaModeCode :
    compiledMode PhysicalGammaReadable.gammaIR =
      PhysicalGammaReadable.gammaFactor.map (fun t=>t.modeAt (Plan.initial t.height)) := by rfl
#print axioms gammaModeCode

theorem gammaSuccModeCode :
    compiledMode PhysicalGammaReadable.gammaSuccIR =
      PhysicalGammaReadable.gammaSuccFactor.map (fun t=>t.modeAt (Plan.initial t.height)) := by rfl
#print axioms gammaSuccModeCode

end PhysicalGammaMode
