import StockModelCutViewSlots
import StockModelStaticList2
import StockModelEmptyGuardRoster
import StockModelCutRootSequent
import StockModelCutExactChildPlan
import StockModelRootCutBoundary

/-! The historical compiler rotations and live Cut Views are the very same
ordered rooted words. Exposure of terminal proper-child compiler rows remains explicit. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCutRootParent
open Bridge Code
open StockSponsor.Static (planPR Rep)
open StockSponsor.Static.Rules (At Return mkCut)
open StockModelCutSource (cutWord)
open StockModelCutFirstCall (sceneRaw src argLeftRaw)
open StockModelCutSecondCall (argRightRaw)
open StockModelCutFinish (billRaw)
open StockModelCutCompilerInduction (replyPacket)
open StockModelCompilerChild (fetched)
open StockModelCutRootRoutes (guards)
open StockModelStaticList2 (twoSlots)
open StockModelEmptyGuardRoster (one_m first_m second_m src_m)
open StockModelRootCutBoundary (cfg lens pivotCode ParentEquation next)
open StockModelSourceGrammar (Parsed)
open StockOriginalLaunchIngress (root emptyCtx width)
open StockSponsorOriginalRawProof (provesPR)
open StockWordFields (nth)
variable {M : Type} [Ops M] [Model M]

theorem root_context (p : M) : nth (cfg p) 0 = emptyCtx (width p) := by
  unfold cfg
  rw [StockOriginalLaunchIngress.actual_root]
  exact headCons _ _

theorem c_model (l r p c b : M) :
    at1 ((At.scenePR (shape:=mkCut)).param (Return × Return)).first.out.pr
      (pairN (pairN l r) (pairN p (pairN c b))) = c := by
  change at1 (one Code.first (one (one sceneRaw src) (one Code.second src))) _ = _
  unfold src
  rw [one_m,one_m,one_m,src_m,one_m,src_m,first_m,second_m,sndPair]
  unfold sceneRaw
  have pp (f g : PR 1) (x : M) : at1 (pair f g) x = pairN (at1 f x) (at1 g x) := by
    unfold at1
    rw [pairE]
  rw [pp,fstPair,one_m,one_m,src]
  rw [src_m,first_m,second_m,sndPair,fstPair]

theorem zero_guards (l r p : M) :
    at1 guards (pairN (pairN l r) (pairN p (pairN (nth (cfg p) 0) Z))) = Z := by
  apply StockModelEmptyGuardRoster.empty_left0 _ _ (width p)
  rw [c_model,root_context]

theorem routes (l r p : M) (admit : at1 provesPR p = O) :
    let x := pairN (pairN l r) (pairN p (pairN (nth (cfg p) 0) Z))
    at1 StockModelCutBillShape.lroute x = twoSlots ∧
    at1 StockModelCutBillShape.rroute x = twoSlots := by
  have d := StockModelCutRootSequent.root_dims l r p admit
  unfold cfg
  rw [StockOriginalLaunchIngress.actual_root]
  exact StockModelCutRootRoutes.exact _ (by
    have g := zero_guards l r p
    unfold cfg at g
    rw [StockOriginalLaunchIngress.actual_root] at g
    exact g) d.1 d.2

theorem initial_plan (p : M) :
    at1 StockSponsorOriginalImage.planRootPR (cfg p) =
      at1 planPR (pairN p (pairN (nth (cfg p) 0) Z)) := by
  change at1 (one planPR StockSponsorOriginalImageBase.rootAddress) (cfg p) = _
  rw [one_m,StockModelRootPlanAt.rootAddress_exact,StockModelRootCutBoundary.root_id]

theorem views (p a A L R : M) (shape : p = cutWord a L R) (parsed : Parsed .proof p) :
    let c := nth (cfg p) 0
    at2 StockCutViewPlan.viewPlanPR (cfg p) (StockModelRootCutBoundary.left p A) =
      StockModelCutBillShape.viewPlan twoSlots (at1 planPR (pairN L (pairN c Z))) ∧
    at2 StockCutViewPlan.viewPlanPR (cfg p) (StockModelRootCutBoundary.right p A) =
      StockModelCutBillShape.viewPlan twoSlots (at1 planPR (pairN R (pairN c Z))) := by
  let c := nth (cfg p) 0
  let t := pairN Z (at1 StockIndexedSourcePRRoofSeed.seedRoofPR (cfg p))
  have seed := StockModelPathCustody.seed (cfg p)
  have q := seed.path_exact
  have q' : at2 StockSponsorSourceLocate.locatePR (cfg p) Z =
      StockModelPlanHits.state (cutWord a L R) c t := by
    calc
      _ = StockModelPlanHits.state (nth (cfg p) 1) c t := q
      _ = _ := congrArg (fun u => StockModelPlanHits.state u c t)
        ((StockModelRootCutBoundary.root_id p).trans shape)
  have hit := StockModelCutExactChildPlan.leftRight (cfg p) Z a L R c t (shape ▸ parsed) q'
  have f : F t = Z := fstPair _ _
  change _ = S (at1 planPR (pairN L (pairN c (F t)))) ∧
    _ = S (at1 planPR (pairN R (pairN c (F t)))) at hit
  rw [f] at hit
  change at2 StockSponsorOriginalImage.planAtPR (cfg p) (StockModelCutScopedDebit.pathAt Z Z) = _ ∧
    at2 StockSponsorOriginalImage.planAtPR (cfg p) (StockModelCutScopedDebit.pathAt Z O) = _ at hit
  constructor
  · unfold StockModelRootCutBoundary.left StockModelCutScopedDebit.leftView
    rw [StockModelCutViewPlan.funded _ _ _ _ _ _ hit.1]
    unfold StockModelCutViewPlan.planned lens
    rw [StockModelCutViewSlots.two]
    rfl
  · unfold StockModelRootCutBoundary.right StockModelCutScopedDebit.rightView
    rw [StockModelCutViewPlan.funded _ _ _ _ _ _ hit.2]
    unfold StockModelCutViewPlan.planned lens
    rw [StockModelCutViewSlots.two]
    rfl

theorem parent (p a A L R : M) (shape : p = cutWord a L R) (parsed : Parsed .proof p)
    (admit : at1 provesPR p = O)
    (hl : F (fetched (pairN L (pairN (nth (cfg p) 0) Z))) = Z)
    (hr : F (fetched (pairN R (pairN (nth (cfg p) 0) Z))) = Z) :
    ParentEquation p A := by
  let c := nth (cfg p) 0
  let w := pairN p (pairN c Z)
  let l := at1 planPR (pairN L (pairN c Z))
  let r := at1 planPR (pairN R (pairN c Z))
  have wk : w = StockModelOriginalCutSelect.key a L R c Z :=
    congrArg (fun z => pairN z (pairN c Z)) shape
  have f : fetched w = pairN Z (at1 billRaw (replyPacket w l r)) := by
    rw [wk]
    exact StockModelCutCompilerInduction.exact a L R c Z (shape ▸ parsed) hl hr
  have pr : at1 planPR w = at1 billRaw (replyPacket w l r) := by
    rw [StockModelOriginalCompiler.exact]
    change G (fetched w) = _
    rw [f,sndPair]
  let l' := at1 (StockModelCutSecondCall.responseRaw argLeftRaw) (pairN w l)
  let r' := at1 (StockModelCutSecondCall.responseRaw argRightRaw) (pairN w r)
  have actualL : G l' = l := by unfold l'; rw [StockModelCutExactChildPlan.response,sndPair]
  have actualR : G r' = r := by unfold r'; rw [StockModelCutExactChildPlan.response,sndPair]
  have rt := routes l' r' p admit
  change at1 StockModelCutBillShape.lroute (pairN (pairN l' r') w) = twoSlots ∧
    at1 StockModelCutBillShape.rroute (pairN (pairN l' r') w) = twoSlots at rt
  have lp := views p a A L R shape parsed
  unfold ParentEquation
  rw [initial_plan]
  change at1 planPR w = _
  rw [pr]
  change at1 billRaw (pairN (pairN l' r') w) = _
  rw [StockModelCutBillShape.exact,actualL,actualR,rt.1,rt.2,lp.1,lp.2]
  rfl

theorem canonical (p a L R : M) (shape : p = cutWord a L R) (parsed : Parsed .proof p)
    (admit : at1 provesPR p = O)
    (hl : F (fetched (pairN L (pairN (nth (cfg p) 0) Z))) = Z)
    (hr : F (fetched (pairN R (pairN (nth (cfg p) 0) Z))) = Z) :
    StockLocalPayment.Window (at1 StockSponsor.Number.chargePR (at1 StockLegacyRootCursor.cmdPR p))
      (at1 StockSponsor.Number.closedPR p)
      (StockModelCutScopedDebit.after (cfg p) (next p (at1 pivotCode a)) (StockModelRootSponsorImage.seedStore (cfg p))) :=
  StockModelRootCutBoundary.canonical p a L R shape parsed admit (parent p a _ L R shape parsed admit hl hr)

#print axioms routes
#print axioms parent
#print axioms canonical
end Aperture.PRA.StockModelCutRootParent
