import StockModelLocateExtend
import StockModelCutScope

/-! Actual source-site plan lookup in arbitrary PRA models. The optional
plan is found at both genuine Cut arms of one authored scope. Constructor
hit is separate from numerical validity/nonzero of the inner Plan. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelPlanHits
open Bridge Code
open StockModelPathAppend (snoc)
open StockModelLocateExtend (next)
open StockSponsorSourceLocate (locatePR child)
open StockSponsorSourceRoofPR (afterPR)
open StockSponsorOriginalImage (planAtPR)
open StockSponsorProviderRooted (addressPR)
open StockSponsorSourceAddressFromLocator (extract)
open StockIndexedSourcePRRoute (stateChildPR)
open StockModelCutSource (cutWord)
open StockModelCutRoutes (real_children)
open StockModelSourceGrammar (Parsed)
open StockIndexedSourcePRBounds (testTag srcTag)
open StockWordFields (const_model)
variable {M : Type} [Ops M] [Model M]

def state (p c t : M) : M := S (pairN p (pairN c t))
def address (p c t : M) : M := pairN p (pairN c (F t))

theorem after_cut (A L R c t : M) :
    at1 afterPR (P (state (cutWord A L R) c t)) = t := by
  rw [state,predS]
  let v := push (pairN (cutWord A L R) (pairN c t)) Fin.elim0
  have v0 : v 0 = pairN (cutWord A L R) (pairN c t) := rfl
  have tg : eval (srcTag StockSponsorSourceRoofPR.proofWord) v = lit 8 := by
    apply StockModelCutRoutes.tag _ _ A L R
    unfold StockSponsorSourceRoofPR.proofWord
    change F (v 0) = _
    rw [v0,fstPair]
  change eval afterPR v = _
  unfold afterPR testTag
  rw [eqIfDiff _ _ _ _ _ (by
        rw [tg,const_model]; exact StockSponsor.PRA.lit_ne (by decide : 8 ≠ 20)),
      eqIfDiff _ _ _ _ _ (by
        rw [tg,const_model]; exact StockSponsor.PRA.lit_ne (by decide : 8 ≠ 22))]
  unfold StockSponsorSourceRoofPR.fieldsWord
  rw [oneE]
  change G (G (v 0)) = _
  rw [v0,sndPair,sndPair]

theorem child_of (p c t a p' c' : M)
    (h : at2 stateChildPR (pairN c p) a = S (pairN c' p')) :
    at2 child (state p c t) a = state p' c' (at1 afterPR (P (state p c t))) := by
  let v := push (state p c t) (push a Fin.elim0)
  have v0 : v 0 = state p c t := rfl
  have v1 : v 1 = a := rfl
  change eval child v = _
  unfold child
  rw [chooseE,Equations.proj,v0,condNZ (show state p c t ≠ Z from Equations.nz _)]
  rw [chooseE,twoE,pairE,oneE,oneE,oneE,oneE,oneE,Equations.proj,Equations.proj,v0,v1]
  change cond (at2 stateChildPR (pairN (F (G (P (state p c t)))) (F (P (state p c t)))) a) _ _ = _
  rw [show P (state p c t) = pairN p (pairN c t) from predS _,fstPair,sndPair,fstPair,h,condS]
  simp only [incE,pairE,oneE,twoE,Equations.proj,v0,v1,fE,gE]
  change S (pairN (G (P (at2 stateChildPR
    (pairN (F (G (P (state p c t)))) (F (P (state p c t)))) a)))
      (pairN (F (P (at2 stateChildPR
        (pairN (F (G (P (state p c t)))) (F (P (state p c t)))) a)))
        (at1 afterPR (P (state p c t))))) = _
  rw [state,predS,sndPair,fstPair,fstPair,h,predS,fstPair,sndPair]
  rfl

theorem cut_children (cfg path A L R ctx t : M) (P : Parsed .proof (cutWord A L R))
    (own : at2 locatePR cfg path = state (cutWord A L R) ctx t) :
    at2 locatePR cfg (snoc path Z) = state L ctx t ∧
    at2 locatePR cfg (snoc path O) = state R ctx t := by
  have lr := real_children A L R ctx P
  constructor
  · rw [next,own,child_of _ _ _ _ _ _ lr.1,after_cut]
  · rw [next,own,child_of _ _ _ _ _ _ lr.2,after_cut]

theorem hit (cfg path p c t : M) (owner : at2 locatePR cfg path = state p c t) :
    ∃ book : M, at2 planAtPR cfg path = S book := by
  let v := push cfg (push path Fin.elim0)
  have v0 : v 0 = cfg := rfl
  have v1 : v 1 = path := rfl
  have hitAddr : at2 addressPR cfg path ≠ Z := by
    change eval (extract locatePR) v ≠ Z
    unfold extract
    rw [chooseE,twoE,Equations.proj,Equations.proj,v0,v1,owner,
      condNZ (show state p c t ≠ Z from Equations.nz _),incE]
    exact Equations.nz _
  refine ⟨at1 StockSponsor.Static.planPR (P (at2 addressPR cfg path)),?_⟩
  change eval (StockSponsorOriginalImageBase.authoredAt StockSponsor.Static.planPR) v = _
  unfold StockSponsorOriginalImageBase.authoredAt
  rw [chooseE,twoE,Equations.proj,Equations.proj,v0,v1,condNZ hitAddr,incE,
    oneE,oneE,twoE,Equations.proj,Equations.proj,v0,v1]
  rfl

theorem both (cfg path A L R ctx t : M) (P : Parsed .proof (cutWord A L R))
    (own : at2 locatePR cfg path = state (cutWord A L R) ctx t) :
    ∃ lb rb : M, at2 planAtPR cfg (snoc path Z) = S lb ∧
      at2 planAtPR cfg (snoc path O) = S rb := by
  have reads := cut_children cfg path A L R ctx t P own
  obtain ⟨l,he⟩ := hit cfg _ _ _ _ reads.1
  obtain ⟨r,hf⟩ := hit cfg _ _ _ _ reads.2
  exact ⟨l,r,he,hf⟩

#print axioms cut_children
#print axioms both
end Aperture.PRA.StockModelPlanHits
