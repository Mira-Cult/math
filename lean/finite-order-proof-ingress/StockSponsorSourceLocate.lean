import StockSponsorSourceLocateBridge
import StockSponsorSourceRoofStep
import StockIndexedSourcePRRoofSeed

/-! Scope and source-head data from the actual verified seek. The
canonical source path (not a material cache key) chooses the occurrence. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsorSourceLocate
open Z3Source
open StockTheoryLeafEnvelope (Cursor Root seek move)
open StockSponsor.Static
open StockSponsorSourceRoofStep (State node actual)
open StockSponsorSourceLocateInit (locateWith)
open StockIndexedSourceScopedRoute (scopedChild moveScoped)
open StockIndexedSourcePRRoofSeed (seedRoofPR seedRoofExact)
open StockIndexedSourceNominalPush (scopeRoof)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (root)
open Aperture.Bridge (PR test)
open Aperture.Code (unary)
open StockIndexedUnifiedPRScaffold (vec)

theorem one_step {N M : Cursor} {i : Nat} (h : move N i = some M) :
    step (node N) i = some (node M) := by
  have e := moveScoped h
  change scopedChild (N.ctx,N.proof) i = some (M.ctx,M.proof) at e
  change (match scopedChild (N.ctx,N.proof) i with
    | none => none
    | some (ctx,p) => some (p,ctx,StockSponsorSourceRoofStep.after (node N))) = _
  rw [e]
  change some (M.proof,M.ctx,StockSponsorSourceRoofStep.after (node N)) = _
  rw [actual h] <;> rfl

def locatePR : PR 2 := locateWith seedRoofPR

theorem locate_exact {R : Root} {p : List Nat} {N : Cursor} (ok : seek R p = some N) :
    test locatePR (root R) (vec p) = code (node N)+1 := by
  refine StockSponsorSourceLocateBridge.exact one_step seedRoofPR ok ?_
  rw [seedRoofExact]
  rfl

#print axioms one_step
#print axioms locate_exact
end StockSponsorSourceLocate
