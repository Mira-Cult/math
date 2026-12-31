import OrdinalAnalysisAdaptersBuchholzMathlib436.FullNumericFirstGenerator
import OrdinalAnalysisAdaptersBuchholzMathlib436.FullNumericLegal
import FiniteOrderAnalysis.HenkinIndexedRows

/-! Actual full alphabet PR row bank in all models of the original
finite-order Stock calculus. This establishes the recursive-row
existence and leastness part of the direct Z₂ proof; the internal
notation rank induction is a distinct obligation. -/
set_option autoImplicit false
namespace ClassicalBuchholz.FullObject
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinLeastRows FiniteOrderAnalysis.HenkinIndexedRows

def programs : Programs :=
  ⟨FullNumeric.legalPR,FullNumeric.OPR,FullNumeric.firstGeneratorPR,FullNumeric.comparePR⟩

theorem omegaRows (B : Base) :
    ∃ G A, (∀ i t, VGraph B G i t ↔ Least B (Guard B programs G i) (LT B programs) t) ∧
      (∀ t, Mem B A t ↔ Least B (TopGuard B programs G) (LT B programs) t) :=
  FiniteOrderAnalysis.HenkinIndexedRows.omegaRows programs

#print axioms omegaRows
end ClassicalBuchholz.FullObject
