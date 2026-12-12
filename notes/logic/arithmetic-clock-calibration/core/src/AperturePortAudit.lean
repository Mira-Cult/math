import AperturePortBounds
import ApertureHeightAudit

namespace Aperture.PositivePort.Sample
open Bridge

/-- The positive certificate must be 1. The first nonempty window
therefore completes at stage 1, code encode(1,1) = 4; the empty window
is already complete at stage 0, code 0. -/
def delay : PR 3 := Code.eqIf (.proj 0) yes
  (Code.ltIf (.proj 1) (.proj 2) yes .zero) .zero

def stale : PR 2 := port delay (flag delay) Code.first .zero

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
theorem distinguish :
    test (comparator delay) 0 4 = 1 ∧
    test (comparator delay) 4 0 = 0 ∧
    test (comparator delay) 0 0 = 0 ∧
    test (comparator delay) 1 0 = 1 ∧
    test (comparator delay) 1 2 = 1 ∧
    test stale 0 4 = 0 := by
  decide +kernel

end Aperture.PositivePort.Sample

#print axioms Aperture.PositivePort.linkAt
#print axioms Aperture.PositivePort.checkedIff
#print axioms Aperture.PositivePort.port
#print axioms Aperture.PositivePort.invalid
#print axioms Aperture.PositivePort.live
#print axioms Aperture.PositivePort.project
#print axioms Aperture.PositivePort.flags
#print axioms Aperture.PositivePort.transport
#print axioms Aperture.PositivePort.recode
#print axioms Aperture.PositivePort.seek
#print axioms Aperture.PositivePort.hit
#print axioms Aperture.PositivePort.chose
#print axioms Aperture.PositivePort.windowOk
#print axioms Aperture.PositivePort.liveCode
#print axioms Aperture.PositivePort.obtains
#print axioms Aperture.PositivePort.comparator
#print axioms Aperture.PositivePort.firstStage
#print axioms Aperture.PositivePort.increasing
#print axioms Aperture.PositivePort.standard
#print axioms Aperture.PositivePort.binary
#print axioms Aperture.PositivePort.realizes
#print axioms Aperture.PositivePort.linear
#print axioms Aperture.PositivePort.irreflexive
#print axioms Aperture.PositivePort.transitive
#print axioms Aperture.PositivePort.guideEq
#print axioms Aperture.PositivePort.guideLe
#print axioms Aperture.PositivePort.padChecked
#print axioms Aperture.PositivePort.transfer
#print axioms Aperture.PositivePort.wellFounded
#print axioms Aperture.PositivePort.sameGuide
#print axioms Aperture.PositivePort.portTree
#print axioms Aperture.PositivePort.proofFamily
#print axioms Aperture.PositivePort.recodedFamily
#print axioms Aperture.PositivePort.fixed
#print axioms Aperture.PositivePort.horizon
#print axioms Aperture.PositivePort.union
#print axioms Aperture.PositivePort.Sample.distinguish
