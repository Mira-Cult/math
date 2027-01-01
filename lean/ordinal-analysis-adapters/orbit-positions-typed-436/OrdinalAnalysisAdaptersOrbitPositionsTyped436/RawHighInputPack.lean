import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawPackCoordinateRun
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseHighApply
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

theorem highPackTemplateRaw (g : Nat) : highPackTemplate g=rawPackCoordinateAt (.var 1) (.var 0) (.var 1) (.var 0) (.var 4) := by
  unfold highPackTemplate
  rw [rawPackCoordinateTerm]
  rfl

theorem highInputPackRaw (g : Nat) (b f j m p : Term) : highInputPack g b f j m p=rawPackCoordinateAt PL L m p b := by
  unfold highInputPack highPendingPack highLexPack
  rw [highPackTemplateRaw,rawPackCoordinateSub,rawPackCoordinateTySub,rawPackCoordinateSub]
  unfold Term.plug
  rw [rawPackCoordinateSub]
  -- Reduce only the three used variables; neither f nor j appears in the coordinate template.
  have e : ((Term.var 4).sub (Term.upSub (highLexSub b f j))).tySub (lexTypes PL L) = (b.ren (·+1)).ren (·+1) := by
    change (((lexShift b).ren (·+1)).tySub (lexTypes PL L))=(b.ren (·+1)).ren (·+1)
    rw [termTySubTermRen,lexShiftTySub]
  rw [e]
  simp only [Term.sub,Term.tySub,Ty.sub,Term.ren,lexTypes,Term.upSub,highLexSub,env,termSubLift,termSubRen,termSubId,pop]
  rw [termSubComp]
  change rawPackCoordinateAt PL L m p (b.sub Term.var)=_
  rw [termSubId]

#print axioms highInputPackRaw
end NativeLongAsk.IterativeCollapseTerms
