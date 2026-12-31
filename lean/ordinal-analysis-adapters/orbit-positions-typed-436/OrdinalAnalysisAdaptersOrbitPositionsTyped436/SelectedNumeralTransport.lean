import OrdinalAnalysisAdaptersOrbitPositionsTyped436.NumericUtilitiesSemantics
import NativeTerminalTrace
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeQuery.NativeTerminalTrace (selectedDet valueNoStep)
open NativeLongAsk.ParametricPR.Typed

theorem silentCancel {t u v : Term} (h : Silent t u) (k : Silent t v) (hv : Value v) : Silent u v := by
  induction h generalizing v with
  | refl=>exact k
  | step e tail ih=>
    cases k with
    | refl=>exact False.elim (valueNoStep hv e)
    | step e' tail'=>
      cases selectedDet e e'
      exact ih tail' hv

theorem numRepAfter {n : Nat} {t u : Term} (h : Silent t u) (r : NumRep n t) : NumRep n u := by
  obtain ⟨v,he,hv⟩:=r
  exact ⟨v,silentCancel h he hv.1,hv⟩

theorem maskRepPrefix {f : Nat→Nat} {t u : Term} (h : Silent t u) (r : MaskRep f u) : MaskRep f t := by
  intro n x hx
  exact numRepPrefix (silentAppL h x) (r n x hx)

theorem maskRepAfter {f : Nat→Nat} {t u : Term} (h : Silent t u) (r : MaskRep f t) : MaskRep f u := by
  intro n x hx
  exact numRepAfter (silentAppL h x) (r n x hx)

theorem maskRepValue {f : Nat→Nat} {t : Term} (r : MaskRep f t) :
    ∃ v, Silent t v ∧ Value v ∧ MaskRep f v := by
  obtain ⟨u,hu,hr⟩:=r 0 (NativeLongAsk.numeral 0) (canonicalNumRep 0)
  obtain ⟨A,b,v,hf,hx,hv,ht⟩:=silentAppToValue hu hr.1 _ _ rfl
  exact ⟨_,hf,.lam _ _,maskRepAfter hf r⟩

#print axioms silentCancel
#print axioms numRepAfter
#print axioms maskRepValue
end NativeLongAsk.IterativeCollapseTerms
