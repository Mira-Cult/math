import StockModelRootPlanAt
import StockModelReturnSym
import StockSponsorRootImage

/-! Canonical initial valuation used by the historical numeric root Bill.
Extracts no supplied producer, history, or reifier. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelRootSponsorImage
open Bridge Code
open StockSponsor.Static (Occurrence)
open StockSponsor.Static.Occurrence (target)
open StockSponsor.Number (rootImagePR loadPR fillPR)
open StockSponsorOriginalImageBase (rootAddress)
open StockSponsorOriginalImage (planRootPR)
open StockStackScore (withTwo)
open StockNextRows (withTwo_fields)
open StockWordFields (nth field_model)
variable {M : Type} [Ops M] [Model M]

def storeAt : PR 1 := (StockSponsor.Static.Rep.storeAt (f:=Occurrence.frame) target).pr
def seedStore (cfg : M) : M := at1 storeAt (at1 rootAddress cfg)

omit [Model M] in
theorem root_addr (cfg : M) :
    at1 StockSponsor.Static.addressPR cfg = at1 rootAddress cfg := by
  change at1 (pair (StockIndexedUnifiedPRArithmetic.field (.proj 0) 1)
    (pair (StockIndexedUnifiedPRArithmetic.field (.proj 0) 0) .zero)) cfg = _
  rfl

theorem image (cfg : M) :
    at1 rootImagePR cfg = withTwo 5 (at1 planRootPR cfg) (seedStore cfg) := by
  let v := push (at1 rootAddress cfg) Fin.elim0
  have v0 : v 0 = at1 rootAddress cfg := rfl
  have c5 : eval (Aperture.Code.constant 5) v = lit 5 := by
    exact StockSponsor.PRA.paintConstE 5 v
  have c0 : eval (Aperture.Code.constant 0) v = Z := Equations.zero _
  have rp : at1 planRootPR cfg = eval StockSponsor.Static.planPR v := by
    unfold planRootPR StockSponsorOriginalImageBase.authoredRoot at1
    rw [oneE]
    rfl
  unfold at1 rootImagePR StockSponsor.Static.fromRoot
  rw [oneE]
  change eval StockSponsor.Static.atImage.pr (push (at1 StockSponsor.Static.addressPR cfg) Fin.elim0) = _
  rw [root_addr]
  change eval (inc (pair (Aperture.Code.constant 5)
      (inc (pair StockSponsor.Static.planPR (inc (pair storeAt (Aperture.Code.constant 0))))))) v = _
  simp only [incE,pairE,c0,c5]
  change _ = withTwo 5 (at1 planRootPR cfg) (seedStore cfg)
  rw [rp]
  rfl

theorem seed_price (cfg : M) :
    at1 loadPR (at1 rootImagePR cfg) = at2 fillPR (at1 planRootPR cfg) (seedStore cfg) := by
  rw [image]
  let w := withTwo 5 (at1 planRootPR cfg) (seedStore cfg)
  let v := push w Fin.elim0
  have v0 : v 0 = w := rfl
  change eval loadPR v = _
  unfold loadPR
  rw [twoE,field_model,field_model,Equations.proj,v0,(withTwo_fields _ _ _).2.1,
    (withTwo_fields _ _ _).2.2]

#print axioms image
#print axioms seed_price
end Aperture.PRA.StockModelRootSponsorImage
