import ParameterFreeReadersPhysicalRank.CPS.Stream
import ParameterFreeReadersPhysical.CPSMatch

namespace ParameterFreeReaders.PhysicalPlacement
open Aperture.Pure.LazyCPS
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem gammaChurchExact :
    churchSource PhysicalGammaReadable.gammaIR =
      some (elaborate VeblenWitness.gammaProgram.term) := rfl

theorem gammaSuccChurchExact :
    churchSource PhysicalGammaReadable.gammaSuccIR =
      some (elaborate VeblenWitness.gammaSuccProgram.term) := rfl

#print axioms gammaChurchExact
#print axioms gammaSuccChurchExact
end ParameterFreeReaders.PhysicalPlacement
