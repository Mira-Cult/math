import OrdinalAnalysisAdaptersCollapseArithmetic436.ClockNativeArithmeticDecision
import OrdinalAnalysis.Adapters

namespace OrdinalAnalysisAdaptersCollapseArithmetic436.VerifiedCollapse
open OrdinalAnalysis OrdinalAnalysis.Adapters
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open FiniteTrace.ClockNative.Parity

def collapseNotation : OrdinalNotation := OrdinalNotation.ofOrder numericOrder
def collapseKey : AdapterKey := ⟨"finite-order arithmetic","clock-native raw collapse",none⟩
def collapseProfile : Profile collapseKey OrdinalNotation := ⟨collapseNotation⟩
def collapseOrderProfile : Profile collapseKey (Order Nat) := ⟨numericOrder⟩
instance collapseProvidesDecision :
    Provides collapseOrderProfile (fun O => Capability.Realization.RawArithmeticDecision O naturalEncoding abi pairDecode) :=
  provide _ _ OrdinalAnalysisAdaptersCollapseArithmetic436.ClockNativeDecision.rawArithmeticDecision
noncomputable instance collapseProvidesIso :
    Provides collapseProfile (fun N => Capability.Notation.OrderIsomorphism hostOrder N.order) :=
  provide _ _ clockNativeOrderIso

#print axioms collapseProvidesDecision
#print axioms collapseProvidesIso
end OrdinalAnalysisAdaptersCollapseArithmetic436.VerifiedCollapse
