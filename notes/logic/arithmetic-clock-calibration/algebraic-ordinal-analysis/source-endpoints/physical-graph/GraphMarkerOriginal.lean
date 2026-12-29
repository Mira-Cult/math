import GraphMarkerSource
import NativeOldSeatActual

/-! Historical original-source endpoint composition. This small wrapper is
source-audited against the public exact historical endpoint; its large joint
historical import closure is not part of the fresh GraphMarkerSource replay.
The compiler and proof transformation themselves are freshly checked. -/
namespace Aperture.MarkerAddress.Graph.Original
open Aperture.PRA.Object Aperture.MarkerAddress.Graph.Source
open StockSponsorOriginalRawProof (provesPR)
open StockSponsor.PRA.Recode (launchPR)

theorem originalIntrinsicDescent :
    Derives plain [] (rootlessIntrinsicFormula provesPR launchPR) :=
  rootlessObjectDescent provesPR launchPR NativeModelAbort.OriginalSource.oldDescent

#print axioms originalIntrinsicDescent
end Aperture.MarkerAddress.Graph.Original
