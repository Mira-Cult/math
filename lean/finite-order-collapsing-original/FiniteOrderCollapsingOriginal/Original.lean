import FiniteOrderCollapsingOriginal.Reindex
import StockSponsorPRARecodeAccepted

/-! Literal historical bare Stock contradiction checker. The existing
29-rule ingress theorem supplies the actual all-model transfer, so the
PRA reduction has no additional checker premise. -/
set_option autoImplicit false
namespace FiniteTrace.ClockNative.Raw.Original
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Object
open FiniteTrace.ClockNative.Raw.Source
open FiniteTrace.ClockNative.Raw.Checker
open StockSponsorOriginalRawProof (provesPR)
open StockSponsor.PRA.Recode (inputPR nativeAccept)

def launch : PR 1 := reindexedLaunch inputPR

theorem launchExact : launch = one DescentReview.Raw.run01 inputPR := rfl

theorem originalClockCollapse :
    Derives plain [] (collapseFormula provesPR launch) :=
  reindexedCollapse provesPR inputPR (fun p ok=>nativeAccept p ok)

#print axioms launchExact
#print axioms originalClockCollapse
end FiniteTrace.ClockNative.Raw.Original
