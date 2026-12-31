import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseFields
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeTypeSubstitution
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
universe u
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

def zeroAtW (k : Term) : Term := rawWAbstract (rawZeroBody (((k.tyRen (·+1)).tyRen (·+1)).ren (·+1)))
theorem zeroAtWValue (k : Term) : Value (zeroAtW k) := .gen _ _

theorem zeroAtWApply (k m : Term) (hm : Value m) :
    Silent (Abstract.rawWApply (zeroAtW k) m)
      (.app (fieldAt (.arr L PL) 2 m) (.app (fieldAt (.arr CN L) 0 m) k)) := by
  have e:=lexicalSilent (rawZeroBody (((k.tyRen (·+1)).tyRen (·+1)).ren (·+1))) PL L m hm
  change Silent _ _ at e
  refine silentTrans e ?_
  unfold hiddenBody typePop
  have h:=termTyPlugTwice (rawZeroBody (((k.tyRen (·+1)).tyRen (·+1)).ren (·+1))) PL L
  change Silent ((((rawZeroBody (((k.tyRen (·+1)).tyRen (·+1)).ren (·+1))).tySub (Ty.upSub (fun | 0=>PL | i+1=>.var i))).tyPlug L).plug m) _
  apply (congrArg (fun t : Term=>Silent (t.plug m) (.app (fieldAt (.arr L PL) 2 m) (.app (fieldAt (.arr CN L) 0 m) k))) h).mpr
  unfold rawZeroBody rawPackageField
  simp only [Term.tySub,rawProjectTySub,termTySubTermRen,termTySubRen,Term.tySub,termTySubId]
  unfold Term.plug
  simp only [Term.sub,rawProjectSub,termSubRen,termSubId]
  exact .refl _

namespace Abstract
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) {g : Nat} (sys : RawOccurrences I lt g)
variable [DecidableEq I] [DecidableRel lt]

theorem collapseZeroSelected (seed : ∀ j,ClassTree wf j) (F : CollapseFields wf sys seed) :
    CollapseFunctionRep wf sys seed (collapseZero (g:=g) (Δ:=[]) (Γ:=[])).term := by
  refine ⟨_,.refl _,.lam _ _,?_⟩
  intro j k hk
  obtain ⟨v,e,hv⟩:=hk
  have hkv : NumRep (sys.label j) v:=⟨v,.refl _,hv⟩
  apply sglobalPrefix wf sys j _ (silentAppR e (.lam _ _))
  apply sglobalPrefix wf sys j _ (rawZeroApply g v hv.1)
  rw [sglobalEq wf sys]
  refine ⟨zeroAtW v,.refl _,zeroAtWValue v,?_⟩
  intro o ho
  apply slocalPrefix wf sys j o _ (zeroAtWApply v _ (F.packageValue o))
  exact F.vecRep j o ho _ _ (F.seedRep j o ho v hkv)

#print axioms collapseZeroSelected
end Abstract
end NativeLongAsk.IterativeCollapseTerms
