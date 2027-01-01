import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawPackCoordinate
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

theorem typeLexShiftSub (A P Q : Ty) : (((A.ren (·+1)).ren (·+1)).sub (lexTypes P Q))=A := by
  rw [Ty.sub_ren,Ty.sub_ren]
  exact Ty.sub_id A

theorem rawPackCoordinateApply (m p j n : Term) (hn : Value n) :
    Silent (Abstract.rawWApply (rawPackCoordinateAt PL L m p j) n) (rawPackBody PL L PL L m p j n) := by
  let body:=rawPackBody ((PL.ren (·+1)).ren (·+1)) ((L.ren (·+1)).ren (·+1)) (.var 1) (.var 0) (lexShift m) (lexShift p) (lexShift j) (.var 0)
  refine silentTrans (lexicalSilent body PL L n hn) ?_
  have e:=termTyPlugTwice body PL L
  apply (congrArg (fun t : Term=>Silent (t.plug n) (rawPackBody PL L PL L m p j n)) e).mpr
  dsimp only [body]
  change Silent (((rawPackBody ((PL.ren (·+1)).ren (·+1)) ((L.ren (·+1)).ren (·+1)) (.var 1) (.var 0) (lexShift m) (lexShift p) (lexShift j) (.var 0)).tySub (lexTypes PL L)).plug n) _
  rw [rawPackBodyTySub]
  simp only [typeLexShiftSub,lexShiftTySub]
  unfold Term.plug
  simp only [rawPackBodySub,termSubRen,termSubId]
  exact .refl _

#print axioms rawPackCoordinateApply
end NativeLongAsk.IterativeCollapseTerms
