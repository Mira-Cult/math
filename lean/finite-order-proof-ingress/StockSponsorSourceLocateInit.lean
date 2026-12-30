import StockSponsorSourceLocateCore

/-! Arithmetic init and full source path computation. The root scalar
seed and actual typed fold can be supplied by independent source-scope
modules; no material solver or runtime lookup contributes to the code. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsorSourceLocateInit
open Z3Source
open StockTheoryLeafEnvelope (Root)
open StockSponsor.Static
open StockSponsorSourceRoofStep (State)
open StockSponsorSourceLocate (step walkLoop walkPrefix)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (root)
open Aperture.Bridge (PR test)
open Aperture.Code
open Aperture.Batch (encode)
open StockIndexedUnifiedPRScaffold (vec)
open StockIndexedUnifiedPRArithmetic (field fieldRun inspectWord inspectVec)
open StockIndexedUnifiedPRRawRoles (lenPR lenExact)
open StockIndexedSourcePRBounds (packVec)
open StockIndexedUnifiedPRTableAt (three run3 runThree)

def locateWith (seed : PR 1) : PR 2 :=
  let R := PR.proj 0
  let p := PR.proj 1
  let first := inc (pair (field R 1) (pair (field R 0) (pair .zero (one seed R))))
  three walkLoop (one lenPR p) first p

theorem run (seed : PR 1) (R : Root) (p : List Nat) :
    test (locateWith seed) (root R) (vec p) =
      code (p.foldlM step (R.original,R.context,[],unary seed (root R))) := by
  unfold test locateWith
  rw [runThree,runOne,runInc,runPair,runPair,runPair,runOne,fieldRun,fieldRun]
  change run3 walkLoop (unary lenPR (vec p))
    (encode (inspectWord (root R) 1)
      (encode (inspectWord (root R) 0) (encode 0 (unary seed (root R))))+1) (vec p) = _
  have C : inspectWord (root R) 0 = code R.context := by
    rw [ns_eq]
    simp [root,packVec,inspectVec]
  have P : inspectWord (root R) 1 = code R.original := by
    change inspectWord (root R) 1 = Aperture.Tier.RigidLazyCompiler.SourceCodes.proof R.original
    simp [root,packVec,inspectVec]
  rw [lenExact,C,P]
  let start : State := (R.original,R.context,[],unary seed (root R))
  change run3 walkLoop p.length (code start+1) (vec p) = _
  rw [walkPrefix _ _ _ (Nat.le_refl _),List.take_length]

#print axioms run
end StockSponsorSourceLocateInit
