import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregateComparatorSyntax
import NativeQueryComputability.GeneratedCutFormulaComputability
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.OrdinaryProofSearchComputability

/-! Exact total recursive literal Stock proof output for the original
finite trace cut, with no assumed target formula-code function. -/
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open Aperture.Bridge Aperture.Code Aperture.Formula Z3Source
open NativeQuery.NativeCertificateSearch
open Aperture.ComputabilityBridge
open ModelTraversal NativeQuery.FormulaMachine
open NativeLongAsk.OrderSemantic.ErasedSynthesis

theorem actualCutTargetCodeComputable : Computable cutTargetCode :=
  goalSequentComputableOfSerial (fun p:Nat×Nat=>p.1+2)
    (fun p=>paddedActual p.1 p.2) (Primrec.nat_add.to_comp.comp Computable.fst (Computable.const 2))
    actualPaddedSyntax

theorem actualCutProofCodeComputable : Computable (fun p:Nat×Nat=>cutProofCode p.1 p.2) :=
  cutProofCodeComputable actualCutTargetCodeComputable

#print axioms actualCutProofCodeComputable
end NativeLongAsk.OrderSemantic.OpenAggregate
