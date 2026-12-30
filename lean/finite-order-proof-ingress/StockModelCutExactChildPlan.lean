import StockModelRootPlanAt
import StockModelCutCompilerInduction

/-! The successful historical Plan hit contains exactly the compiler's same
original proof, context and nominal scope. A mere Some is not enough. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCutExactChildPlan
open Bridge Code
open StockSponsorOriginalImage (planAtPR)
open StockSponsorOriginalImageBase (authoredAt)
open StockSponsorProviderRooted (addressPR)
open StockSponsorSourceAddressFromLocator (extract addressRep)
open StockSponsorSourceLocate (locatePR)
open StockModelPlanHits (state)
open StockModelCutSource (cutWord)
open StockModelPathAppend (snoc)
open StockModelSourceGrammar (Parsed)
open StockSponsor.Static (planPR)
open StockModelOriginalCutSelect (key)
open StockModelCutSecondCall (responseRaw)
open StockModelCutFirstCall (src)
variable {M : Type} [Ops M] [Model M]

theorem lookup (cfg path p c t : M) (owner : at2 locatePR cfg path = state p c t) :
    at2 addressPR cfg path = S (pairN p (pairN c (F t))) := by
  let v := push cfg (push path Fin.elim0)
  have v0 : v 0 = cfg := rfl
  have v1 : v 1 = path := rfl
  change eval (extract locatePR) v = _
  unfold extract
  rw [chooseE,twoE,Equations.proj,Equations.proj,v0,v1,owner,state,condS,incE,oneE,oneE,twoE,
    Equations.proj,Equations.proj,v0,v1,owner,state]
  change S (at1 addressRep.out.pr (P (S (pairN p (pairN c t))))) = _
  rw [predS]
  rw [StockModelRootPlanAt.projection]

theorem actual_plan (cfg path p c t : M) (owner : at2 locatePR cfg path = state p c t) :
    at2 planAtPR cfg path = S (at1 planPR (pairN p (pairN c (F t)))) := by
  let v := push cfg (push path Fin.elim0)
  have v0 : v 0 = cfg := rfl
  have v1 : v 1 = path := rfl
  change eval (authoredAt planPR) v = _
  unfold authoredAt
  rw [chooseE,twoE,Equations.proj,Equations.proj,v0,v1,lookup _ _ _ _ _ owner,condS,incE,oneE,oneE,twoE,
    Equations.proj,Equations.proj,v0,v1,lookup _ _ _ _ _ owner]
  change S (at1 planPR (P (S (pairN p (pairN c (F t)))))) = _
  rw [predS]

theorem leftRight (cfg p a L R c t : M) (P : Parsed .proof (cutWord a L R))
    (owner : at2 locatePR cfg p = state (cutWord a L R) c t) :
    at2 planAtPR cfg (snoc p Z) = S (at1 planPR (pairN L (pairN c (F t)))) ∧
    at2 planAtPR cfg (snoc p O) = S (at1 planPR (pairN R (pairN c (F t)))) := by
  have h := StockModelPlanHits.cut_children cfg p a L R c t P owner
  exact ⟨actual_plan _ _ _ _ _ h.1,actual_plan _ _ _ _ _ h.2⟩

theorem response (which : PR 1) (w r : M) :
    at1 (responseRaw which) (pairN w r) =
      pairN (at1 StockSponsor.Static.Occurrence.inferAt.out.pr (at1 which w)) r := by
  let v := push (pairN w r) Fin.elim0
  have v0 : v 0 = pairN w r := rfl
  change eval (responseRaw which) v = _
  unfold responseRaw src
  simp only [pairE,oneE,Equations.proj,v0,fE,gE,fstPair,sndPair]

#print axioms lookup
#print axioms leftRight
#print axioms response
end Aperture.PRA.StockModelCutExactChildPlan
