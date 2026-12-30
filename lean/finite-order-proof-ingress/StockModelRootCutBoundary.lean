import StockModelLocatedCutDebit
import StockModelRootSponsorImage
import StockModelFullRootCmd
import SourceProofTransport.Sponsor.StockSponsorTranslate

/-! Actual root Cut boundary: the prior valuation is the real legacy
launch valuation, not freshly supplied credit. The ordered two-entry
lens is fixed by the original negative singleton root. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelRootCutBoundary
open Bridge Code
open StockModelFullRootCmd (roof data oldRole capture authored)
open StockModelCutScopedDebit (leftView rightView before after)
open StockModelCutHandoff (runCut)
open StockModelRootSponsorImage (seedStore seed_price)
open StockModelPathCustody (At seed)
open StockLocalPayment (Window)
open StockModelCutSource (cutWord)
open StockSponsor.Number (closedPR chargePR)
open StockSponsorOriginalRawProof (provesPR)
open StockLegacyRootCursor (cmdPR)
open StockIndexedSourcePRSupportRoot (supportRoot)
open StockNextRows (n3 n3_fields)
open StockStackScore (withOne withTwo)
open StockWordFields (nth)
open StockModelSourceGrammar (Parsed)
variable {M : Type} [Ops M] [Model M]

def cfg (p : M) := at1 supportRoot p
def roleAt (p arm : M) := at3 StockModelCutRoles.edgePR (roof p) Z arm

def lens (p arm sign : M) : M :=
  withTwo 21 (n3 20 Z (roleAt p arm) sign) (withTwo 21 (n3 20 O oldRole (data p)) Z)

def left (p a : M) :=
  leftView (cfg p) (roof p) Z a (StockModelCutScopedDebit.leftF (roof p) Z a) (lens p Z (withOne 18 a))

def right (p a : M) :=
  rightView (cfg p) (roof p) Z a (StockModelCutScopedDebit.rightF (roof p) Z a) (lens p O (withOne 17 a))

def next (p a : M) := runCut (at1 cmdPR p) Z a (left p a) (right p a)

theorem root_id (p : M) : nth (cfg p) 1 = p := by
  unfold cfg
  rw [StockOriginalLaunchIngress.actual_root]
  simp [StockOriginalLaunchIngress.root,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]

def pivotCode : PR 1 :=
  let src := StockSponsor.Static.Rep.ofInput (id : Z3Source.Fm → Z3Source.Fm)
  ((StockSponsor.Static.Rep.fixed ([] : StockSponsor.Static.Scope)).RichGentzen_form src).out.pr

theorem pivot_typed (a : Z3Source.Fm) :
    Aperture.Code.unary pivotCode (Aperture.Tier.RigidLazyCompiler.SourceCodes.form a) =
      StockIndexedUnifiedPRPaint.termWord (RichGentzen.form RichGentzen.names a) :=
  ((StockSponsor.Static.Rep.fixed ([] : StockSponsor.Static.Scope)).RichGentzen_form
    (StockSponsor.Static.Rep.ofInput (id : Z3Source.Fm → Z3Source.Fm))).out.run a

noncomputable section
/-- This equation is exactly the unresolved compiler join, stated on the
actual historical seed and the two computed source-site Plan words. -/
def ParentEquation (p a : M) : Prop :=
  at1 StockSponsorOriginalImage.planRootPR (cfg p) =
    StockModelCutPrice.reservePlan (StockModelCutPrice.pushPlan
      (at2 StockCutViewPlan.viewPlanPR (cfg p) (left p a))
      (at2 StockCutViewPlan.viewPlanPR (cfg p) (right p a)))
end

theorem with_parent (p a A L R : M) (shape : p = cutWord a L R)
    (parse : Parsed .proof p) (admit : at1 provesPR p = O) (parent : ParentEquation p A) :
    Window (at1 chargePR (at1 cmdPR p)) (at1 closedPR p)
      (after (cfg p) (next p A) (seedStore (cfg p))) := by
  have own :
      At (cfg p) Z O (cutWord a L R) (nth (cfg p) 0)
        (pairN Z (at1 StockIndexedSourcePRRoofSeed.seedRoofPR (cfg p))) := by
    have r := seed (cfg p)
    rw [show nth (cfg p) 1 = cutWord a L R from (root_id p).trans shape] at r
    exact r
  have old := StockModelLocatedCutDebit.exact (cfg p) O (nth (cfg p) 0) _ a L R
    (roof p) (authored p) (roof p) (capture p) Z A
    (StockModelCutScopedDebit.leftF (roof p) Z A) (StockModelCutScopedDebit.rightF (roof p) Z A)
    (lens p Z (withOne 18 A)) (lens p O (withOne 17 A)) (seedStore (cfg p)) own (shape ▸ parse)
  have op : at1 closedPR p = before (cfg p) (left p A) (right p A) (seedStore (cfg p)) := by
    rw [← StockLegacyInitGate.initial_price p admit,
      StockLegacyInitGate.quote_init _ (StockLegacyInitGate.initial_ok _ admit),
      StockLegacyInitGate.id_from_seed]
    change at1 StockSponsor.Number.loadPR (at1 StockSponsor.Number.rootImagePR (cfg p)) = _
    rw [seed_price,parent]
    rfl
  rw [op,next,StockModelFullRootCmd.exact]
  exact old.2.2.2.2.2

theorem canonical (p a L R : M) (shape : p = cutWord a L R) (parse : Parsed .proof p)
    (admit : at1 provesPR p = O) (parent : ParentEquation p (at1 pivotCode a)) :
    Window (at1 chargePR (at1 cmdPR p)) (at1 closedPR p)
      (after (cfg p) (next p (at1 pivotCode a)) (seedStore (cfg p))) :=
  with_parent p a _ L R shape parse admit parent

#print axioms pivot_typed
#print axioms canonical
#print axioms with_parent
end Aperture.PRA.StockModelRootCutBoundary
