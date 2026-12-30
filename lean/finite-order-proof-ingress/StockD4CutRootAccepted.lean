import StockD4CodeIntro
import StockModelCutRootComplete

/-! The real new root compiler evaluates the two old proper-child keys and
adds the two genuinely priced ordered identity rotations. It is accepted
once the same child compiler has supplied its induction hypotheses at those
keys. Root Plan is not a premise; it is the actual historical Plan equation. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4CutRootAccepted
open Bridge
open StockSponsor.PRA
open StockD4CodeHeader (mk plan)
open StockD4RootRoof (rootM)
open StockD4OriginalCutPort (boot wrapThin)
open StockD4CanonicalCheck (codeOk)
open StockD4CodeIntro (cutCode)
open StockModelRootCutBoundary (cfg pivotCode ParentEquation)
open StockModelCutSource (cutWord)
open StockModelStaticList2 (twoSlots)
open StockSponsor.Static (planPR)
open StockWordFields (nth)
open StockSponsorOriginalRawProof (provesPR)
variable {M : Type} [Ops M] [Model M]

theorem old_plan (p a L R : M) (shape : p = cutWord a L R) (admit : at1 provesPR p = O) :
    let c := nth (cfg p) 0
    let l := at1 planPR (pairN L (pairN c Z))
    let r := at1 planPR (pairN R (pairN c Z))
    at1 StockSponsorOriginalImage.planRootPR (cfg p) = cutM (thinM twoSlots l) (thinM twoSlots r) := by
  intro c l r
  have ok := ((provesPR_iff p).mp admit).1
  have sides := StockModelCutRootParent.views p a (at1 pivotCode a) L R shape ok
  have eq := StockModelCutRootComplete.parent p a (at1 pivotCode a) L R shape admit
  unfold ParentEquation at eq
  rw [sides.1,sides.2] at eq
  exact eq

theorem actual (term : PR 2) (childCompiler : PR 1) (a L R : M)
    (admit : at1 provesPR (cutWord a L R) = O) :
    let p := cutWord a L R
    let c := nth (cfg p) 0
    let l := at1 childCompiler (pairN L (pairN c Z))
    let r := at1 childCompiler (pairN R (pairN c Z))
    let A := at1 pivotCode a
    plan l = at1 planPR (pairN L (pairN c Z)) →
    plan r = at1 planPR (pairN R (pairN c Z)) →
    at2 (codeOk term) l (consN (sNegM A) rootM) = O →
    at2 (codeOk term) r (consN (sPosM A) rootM) = O →
    at2 (codeOk term) (G (at1 (boot childCompiler) p)) (F (at1 (boot childCompiler) p)) = O := by
  intro p c l r A hl hr hL hR
  let F0 : M := rootM
  let leftF := consN (sNegM A) F0
  let rightF := consN (sPosM A) F0
  let l' := wrapThin leftF l
  let r' := wrapThin rightF r
  have L' : at2 (codeOk term) l' leftF = O := StockD4CodeIntro.original_thin term (sNegM A) _ l hL
  have R' : at2 (codeOk term) r' rightF = O := StockD4CodeIntro.original_thin term (sPosM A) _ r hR
  have top := StockD4CodeIntro.cut term F0 A l' r' L' R'
  have lp : plan l' = thinM twoSlots (at1 planPR (pairN L (pairN c Z))) := by
    unfold l' wrapThin
    rw [StockD4CodeHeader.plan_mk,hl]
  have rp : plan r' = thinM twoSlots (at1 planPR (pairN R (pairN c Z))) := by
    unfold r' wrapThin
    rw [StockD4CodeHeader.plan_mk,hr]
  have e : at1 StockSponsorOriginalImage.planRootPR (cfg p) = cutM (plan l') (plan r') := by
    rw [lp,rp]
    exact old_plan p a L R rfl admit
  change at2 (codeOk term)
    (G (at1 (StockD4RootPlanPort.init (StockD4OriginalCutPort.buildIns childCompiler)) p))
    (F (at1 (StockD4RootPlanPort.init (StockD4OriginalCutPort.buildIns childCompiler)) p)) = O
  unfold StockD4RootPlanPort.init
  rw [StockD4RootRoof.init_eval,fstPair,sndPair,StockD4RootPlanPort.retained,
    StockD4OriginalCutPort.fields_retained,e]
  exact top

#print axioms old_plan
#print axioms actual
end Aperture.PRA.StockD4CutRootAccepted
