import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedLiftRep
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedRawPackages
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawCollapseAtSyntax
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
universe u
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeLongAsk.ParametricPR.Typed
open NativeQuery.NativeSelectedSemantics

theorem rawCollapseAtRun (g : Nat) (m c j a : Term) (hm : Value m) :
    Silent (rawCollapseAt g (rawUPack m) c j a)
      (.app (rawLiftAt g m) (rawExtractAt PL L m j (rawWApplyAt PL L (.app (rawCollapseFold g a c) j) m))) := by
  unfold rawCollapseAt rawWAbstract
  let b:=rawCollapseAtBody g a c j
  refine silentTrans (rawUReceiveSilent m b L hm) ?_
  have e:=termTyPlugTwice b PL L
  apply (congrArg (fun t : Term=>Silent (t.plug m) (.app (rawLiftAt g m) (rawExtractAt PL L m j (rawWApplyAt PL L (.app (rawCollapseFold g a c) j) m)))) e).mpr
  dsimp only [b]
  change Silent (((rawCollapseAtBody g a c j).tySub (lexTypes PL L)).plug m) _
  simp only [rawCollapseAtBody,Term.tySub,rawLiftFnAtTySub,rawExtractTySub,rawWApplyTySub,lexShiftTySub]
  unfold Term.plug
  simp only [Term.sub,rawLiftFnAtSub,rawExtractSub,rawWApplySub,termSubRen,termSubId]
  exact .refl _

namespace Abstract
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) {g : Nat} (sys : RawOccurrences I lt g)
variable [DecidableEq I] [DecidableRel lt]

theorem rawFoldSelected (a : I) (seed : ∀ j,ClassTree wf j) (F : CollapseFields wf sys seed)
    (P : HighPackRep wf sys) (c : Tm g [] [] CTy) (hc : TagCompareRep sys c.term)
    (t : ClassTree wf a) (x : Term) (hr : STree wf sys a t x) :
    CollapseFunctionRep wf sys (fun j=>collapse wf seed t j) (rawCollapseFold g x c.term) := by
  let h:=selectedCollapseAnswer wf sys a seed F P c hc
  exact streeFold wf sys a t x hr h

theorem rawCollapseAtSelected (seed : ∀ j,ClassTree wf j) (F : CollapseFields wf sys seed)
    (P : HighPackRep wf sys) (Laws : LiftPackageRep wf sys) (c : Tm g [] [] CTy) (hc : TagCompareRep sys c.term)
    (u : Term) (o : sys.Occ) (hu : Silent u (rawUPack (sys.package o))) (a j : I) (ho : sys.contains o j)
    (t : ClassTree wf a) (x k : Term) (hx : STree wf sys a t x) (hk : NumRep (sys.label j) k) :
    STree wf sys j (collapse wf seed t j) (rawCollapseAt g u c.term k x) := by
  unfold rawCollapseAt
  apply streePrefix wf sys j _ (silentAppL (silentSpec hu L) _)
  apply streePrefix wf sys j _ (rawCollapseAtRun g _ c.term k x (F.packageValue o))
  apply Laws j o ho
  apply F.extractRep j o ho _ _ _ hk
  apply sglobalAt wf sys j _ _ _ o ho
  exact collapseFunctionApply wf sys _ (rawFoldSelected wf sys a seed F P c hc t x hx) j hk

#print axioms rawCollapseAtSelected
end Abstract
end NativeLongAsk.IterativeCollapseTerms
