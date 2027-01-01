import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawPackCoordinateRun
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedRawPackages
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

def rawLocalizeBody (b f p : Term) : Term :=
  let j:=lexShift b
  let q:=rawWApplyAt (.var 1) (.var 0) (.app (Abstract.rawBank (lexShift p)) j) (.var 0)
  .app (lexShift f) (rawPackCoordinateAt (.var 1) (.var 0) (.var 0) q j)
def rawLocalizeHigh (R : Ty) (u b f : Term) : Term := .lam PL
  (.app (.spec (u.ren (·+1)) R) (rawWAbstract (rawLocalizeBody (b.ren (·+1)) (f.ren (·+1)) (.var 0))))

theorem rawBankSubEq (p : Term) (s : Nat→Term) : (Abstract.rawBank p).sub s=Abstract.rawBank (p.sub s) := rawProjectSub _ _ _ _ _ (by decide)
theorem rawBankTySubEq (p : Term) (s : Nat→Ty) : (Abstract.rawBank p).tySub s=Abstract.rawBank (p.tySub s) := by
  have hL : L.sub s=L := by simp only [L,Ty.sub,arrowsSub,List.map_cons,List.map_nil,closedCNSub,closedWSub,Ty.upSub]
  simp only [Abstract.rawBank,rawProjectTySub,List.map_cons,List.map_nil,Ty.sub,closedCNSub,closedWSub,hL]

theorem rawLocalizeBodySub (b f p : Term) (s : Nat→Term) :
    (rawLocalizeBody b f p).sub (Term.upSub (fun i=>((s i).tyRen (·+1)).tyRen (·+1)))=rawLocalizeBody (b.sub s) (f.sub s) (p.sub s) := by
  simp only [rawLocalizeBody,Term.sub,rawPackCoordinateSub,rawWApplySub,rawBankSubEq,lexShiftSubRaw,Term.upSub]

theorem rawLocalizeHighSub (R : Ty) (u b f : Term) (s : Nat→Term) :
    (rawLocalizeHigh R u b f).sub s=rawLocalizeHigh R (u.sub s) (b.sub s) (f.sub s) := by
  simp only [rawLocalizeHigh,rawWAbstract,Term.sub,rawLocalizeBodySub,termSubLift]
  rfl

theorem rawLocalizeBodyTySub (b f p : Term) (s : Nat→Ty) :
    (rawLocalizeBody b f p).tySub (Ty.upSub (Ty.upSub s))=rawLocalizeBody (b.tySub s) (f.tySub s) (p.tySub s) := by
  have h (t : Term) : (lexShift t).tySub (Ty.upSub (Ty.upSub s))=lexShift (t.tySub s):=by
    simp only [lexShift,termTySubTermRen,termTySubLift]
  simp only [rawLocalizeBody,Term.tySub,rawPackCoordinateTySub,rawWApplyTySub,rawBankTySubEq,h,Ty.sub,Ty.upSub]
  rfl

theorem rawLocalizeHighTySub (R : Ty) (u b f : Term) (s : Nat→Ty) :
    (rawLocalizeHigh R u b f).tySub s=rawLocalizeHigh (R.sub s) (u.tySub s) (b.tySub s) (f.tySub s) := by
  have hPL : PL.sub s=PL := by
    have hL : L.sub s=L := by simp only [L,Ty.sub,arrowsSub,List.map_cons,List.map_nil,closedCNSub,closedWSub,Ty.upSub]
    simp only [PL,recordSub,List.map_cons,List.map_nil,Ty.sub,closedCNSub,closedWSub,hL]
  simp only [rawLocalizeHigh,rawWAbstract,Term.tySub,termTySubTermRen,rawLocalizeBodyTySub,hPL,mSub,Ty.sub,Ty.upSub]
  rfl

theorem rawLocalizeHighRun (R : Ty) (u b f p v m : Term) (hp : Silent p v) (hv : Value v)
    (hu : Silent u (rawUPack m)) (hm : Value m) :
    Silent (.app (rawLocalizeHigh R u b f) p)
      (.app f (rawPackCoordinateAt PL L m (Abstract.rawWApply (.app (Abstract.rawBank v) b) m) b)) := by
  refine silentTrans (silentAppR hp (.lam _ _)) ?_
  have e:=silentBeta PL (.app (.spec (u.ren (·+1)) R) (rawWAbstract (rawLocalizeBody (b.ren (·+1)) (f.ren (·+1)) (.var 0)))) hv
  unfold Term.plug at e
  simp only [Term.sub,rawWAbstract,rawLocalizeBodySub,termSubRen,termSubId] at e
  refine silentTrans e ?_
  refine silentTrans (silentAppL (silentSpec hu R) _) ?_
  refine silentTrans (rawUReceiveSilent m (rawLocalizeBody b f v) R hm) ?_
  have eq:=termTyPlugTwice (rawLocalizeBody b f v) PL L
  apply (congrArg (fun t : Term=>Silent (t.plug m) (.app f (rawPackCoordinateAt PL L m (Abstract.rawWApply (.app (Abstract.rawBank v) b) m) b))) eq).mpr
  change Silent (((rawLocalizeBody b f v).tySub (lexTypes PL L)).plug m) _
  simp only [rawLocalizeBody,Term.tySub,rawPackCoordinateTySub,rawWApplyTySub,rawBankTySubEq,lexShiftTySub]
  unfold Term.plug
  simp only [Term.sub,rawPackCoordinateSub,rawWApplySub,rawBankSubEq,termSubRen,termSubId]
  exact .refl _

#print axioms rawLocalizeHighSub
#print axioms rawLocalizeHighTySub
#print axioms rawLocalizeHighRun
end NativeLongAsk.IterativeCollapseTerms
