import StockSponsorSourceRoofLaw
import StockIndexedSourceNominalPush

/-! Discharge the source-step guard-roof laws using exact original
scope results, including the negative ExL aperture. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsorSourceRoofStep
open Z3Source RichGentzen
open StockSponsor.Static
open StockTheoryLeafEnvelope (Cursor)
open StockSponsorSourceRoofLaw (Laws)
open StockIndexedSourceNominalPush (scopeRoof moveRoof eigenCount exCheck)
open StockIndexedSourceNominalRoof (bracketRoof exRoof)
open StockSponsorSourceEigen (allLabel exLabel)

def node : Cursor → State := StockSponsorSourceRoofLaw.node scopeRoof

theorem count (p : Pf) : eigenCount p = (sort p).elim 0 (fun _ => 1) := by
  cases p <;> rfl

set_option maxHeartbeats 35000 in
theorem originalLaws : Laws scopeRoof where
  advance h := by rw [moveRoof h,count]
  all {N} {q} checked := by
    have well : q.wf N.ctx = true := Z3Source.OpenWf.checked checked
    unfold allLabel Scope.roof scopeRoof
    rw [Scope.trace_eq,bracketRoof _ _ _ well]
  ex {N} {s} {a} {b q} {p} origin checked := by
    have h : infer N.ctx (.exL s a b p) = some q := by simpa only [origin] using checked
    have wh := (exCheck h).2
    have well : q.wf N.ctx = true := Z3Source.OpenWf.checked checked
    unfold exLabel Scope.roof scopeRoof
    rw [Scope.trace_eq,exRoof _ _ _ _ _ well wh]

theorem actual {N M : Cursor} {i : Nat} (h : StockTheoryLeafEnvelope.move N i = some M) :
    after (node N) = (node M).2.2 :=
  StockSponsorSourceRoofLaw.actual originalLaws h

#print axioms originalLaws
#print axioms actual
end StockSponsorSourceRoofStep
