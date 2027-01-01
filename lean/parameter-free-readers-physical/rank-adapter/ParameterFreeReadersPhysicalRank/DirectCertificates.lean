import ParameterFreeReadersPhysicalRank.DirectTyping
namespace ParameterFreeReaders.VeblenWitness.DirectIR
open Aperture.Graded.Port Aperture.Graded.ParametricRealize
open ParameterFreeReaders.PhysicalPlacement
set_option maxRecDepth 32768
set_option maxHeartbeats 0

#eval gammaPlan.map FactorPlan.height
#eval gammaSuccPlan.map FactorPlan.height
#eval gammaTyped.isSome
#eval gammaSuccTyped.isSome

theorem gammaModeCode : modeIR gammaIR = gammaPlan.map (fun t=>t.modeAt (Plan.initial t.height)) := rfl
#print axioms gammaModeCode
theorem gammaSuccModeCode : modeIR gammaSuccIR = gammaSuccPlan.map (fun t=>t.modeAt (Plan.initial t.height)) := rfl
#print axioms gammaSuccModeCode
theorem gammaFound : gammaTyped.isSome=true := rfl
#print axioms gammaFound
theorem gammaSuccFound : gammaSuccTyped.isSome=true := rfl
#print axioms gammaSuccFound
end ParameterFreeReaders.VeblenWitness.DirectIR
