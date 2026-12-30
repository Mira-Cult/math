import GraphMarkerOriginalDirect

open Aperture.PRA.Object
open Aperture.MarkerAddress.Graph.Source
open Aperture.MarkerAddress.Graph.OriginalDirect
open StockSponsorOriginalRawProof (provesPR)
open StockSponsor.PRA.Recode (inputPR)

#check provesPR
#check inputPR
#check launchPR
#check originalIntrinsicDescent
#print axioms provesPR
#print axioms inputPR
#print axioms launchPR
#print axioms StockSponsor.PRA.Recode.nativeAccept
#print axioms originalIntrinsicDescent
