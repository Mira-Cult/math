import StockModelPathCustody

/-! The root lookup reaches the same actual canonical address as the
legacy root-image writer. No source-width approximation is used here. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelRootPlanAt
open Bridge Code
open StockWordFields (nth field_model)
open StockSponsorOriginalImageBase (rootAddress authoredAt authoredRoot)
open StockSponsorOriginalImage (planAtPR planRootPR)
open StockSponsorProviderRooted (addressPR)
open StockSponsorSourceAddressFromLocator (extract addressRep)
open StockSponsorSourceLocate (locatePR walkLoop)
open StockModelLocateExtend (locate walk start)
open StockIndexedSourcePRRoofSeed (seedRoofPR)
variable {M : Type} [Ops M] [Model M]

theorem rootAddress_exact (cfg : M) :
    at1 rootAddress cfg = pairN (nth cfg 1) (pairN (nth cfg 0) Z) := by
  unfold at1 rootAddress
  simp only [pairE,field_model,Equations.proj,Equations.zero] <;> rfl

theorem empty_locate (cfg : M) : at2 locatePR cfg Z = StockModelLocateExtend.start cfg := by
  rw [locate]
  have small : StockModelPathAppend.len (Z : M) = Z := StockActualTable.length_zero
  rw [small]
  unfold walk at3 walkLoop
  rw [Equations.recZ,Equations.proj]
  rfl

theorem projection (p c t : M) :
    at1 addressRep.out.pr (pairN p (pairN c t)) = pairN p (pairN c (F t)) := by
  change at1 (pair (one first (.proj 0))
    (pair (one first (one second (.proj 0))) (one first (one second (one second (.proj 0)))))) _ = _
  unfold at1
  simp only [pairE,oneE,Equations.proj,fE,gE]
  change pairN (F (pairN p (pairN c t))) (pairN (F (G (pairN p (pairN c t))))
    (F (G (G (pairN p (pairN c t)))))) = _
  rw [fstPair,sndPair,fstPair,sndPair]

theorem lookup (cfg : M) : at2 addressPR cfg Z = S (at1 rootAddress cfg) := by
  let v := push cfg (push (Z : M) Fin.elim0)
  have v0 : v 0 = cfg := rfl
  have v1 : v 1 = Z := rfl
  change eval (extract locatePR) v = _
  unfold extract
  rw [chooseE,twoE,Equations.proj,Equations.proj,v0,v1,empty_locate,incE]
  unfold StockModelLocateExtend.start
  rw [condS,oneE,oneE,twoE,Equations.proj,Equations.proj,v0,v1,empty_locate]
  unfold StockModelLocateExtend.start
  change S (at1 addressRep.out.pr (P (S (pairN (nth cfg 1)
    (pairN (nth cfg 0) (pairN Z (at1 seedRoofPR cfg))))))) = _
  rw [predS,projection,fstPair,rootAddress_exact]

theorem exact (cfg : M) : at2 planAtPR cfg Z = S (at1 planRootPR cfg) := by
  let v := push cfg (push (Z : M) Fin.elim0)
  have v0 : v 0 = cfg := rfl
  have v1 : v 1 = Z := rfl
  change eval (authoredAt StockSponsor.Static.planPR) v = _
  unfold authoredAt
  rw [chooseE,twoE,Equations.proj,Equations.proj,v0,v1,lookup,condS,
    incE,oneE,oneE,twoE,Equations.proj,Equations.proj,v0,v1,lookup]
  change S (at1 StockSponsor.Static.planPR (P (S (at1 rootAddress cfg)))) = _
  rw [predS]
  unfold planRootPR authoredRoot at1
  rw [oneE]
  rfl

#print axioms projection
#print axioms exact
end Aperture.PRA.StockModelRootPlanAt
