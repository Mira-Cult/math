import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedOccurrenceLimit
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed (MaskRep CmpRep)

variable {g : Nat} (valid : Tm g [] [] ValidTy) (before : Tm g [] [] BeforeTy)
variable (P : Nat→Nat) (R : Nat→Nat→Nat) (hp : MaskRep P valid.term) (hr : CmpRep R before.term)
include hp hr

def generatedOccurrenceAnswer : JAnswer g U where
  kind := UG _ _
  leaf := (generatedLeafHandler valid before).term
  succ := (generatedSuccHandler valid before).term
  limit := (generatedLimitHandler valid before).term
  leafValue := .lam _ _
  succValue := .lam _ _
  limitValue := .lam _ _
  rep := TreeOccurrence g P R
  closePrefix := TreeOccurrence.prefix
  leafLaw a k := generatedLeafOccurrence valid before P R hp hr a k
  succLaw a d k r := generatedSuccOccurrence valid before P R hp hr a d k r
  limitLaw a cover children k c f := generatedLimitOccurrence valid before P R hp hr a cover children k c f

theorem generatedOccurrence (tree : Tm g [] [] J) (d : Decorated) (r : JRep g d tree.term) :
    TreeOccurrence g P R d (generatedPackage tree valid before).term := by
  rw [generatedPackageHandlers]
  exact r.fold (generatedOccurrenceAnswer valid before P R hp hr)

#print axioms generatedOccurrence
end NativeLongAsk.IterativeCollapseTerms
