import OrdinalAnalysis.Registry
import OrdinalAnalysisAdapters436.GradedClocks
import OrdinalAnalysisAdapters436.ArithmeticSource

set_option autoImplicit false
namespace OrdinalAnalysisAdapters436.Registry
open OrdinalAnalysis.Registry

def clockRoot (g d : Nat) :=
  entry ⟨"Finite-order arithmetic: machine family only", "Graded clock fixed-root accessibility"⟩
    (PLift.up (OrdinalAnalysisAdapters.GradedClocks.clockRoot g d))

def clockOrders :=
  entry ⟨"Finite-order arithmetic: machine family only", "Graded clock rootless literal orders"⟩
    (PLift.up OrdinalAnalysisAdapters.GradedClocks.literalAll_wf,
     PLift.up OrdinalAnalysisAdapters.GradedClocks.literalAll_linear,
     PLift.up OrdinalAnalysisAdapters.GradedClocks.literalHistories_wf,
     OrdinalAnalysisAdapters.GradedClocks.literalAllDecisions,
     OrdinalAnalysisAdapters.GradedClocks.literalHistoryDecisions,
     OrdinalAnalysisAdapters.GradedClocks.literalTypedPR)

def clockCeiling (g d : Nat) (full : Bool) :=
  entry ⟨"Finite-order arithmetic: machine family only", "Graded clock tree ceiling"⟩
    (PLift.up (OrdinalAnalysisAdapters.GradedClocks.capCeiling g d full))

def finiteSource (n : Nat) :=
  entry ⟨"Finite-order arithmetic: source calculus only", "Closed original proof admission at level n"⟩
    (ArithmeticSource.finitePresentation n)

def omegaSource :=
  entry ⟨"Finite-order arithmetic: source calculus only", "Finite-support source union"⟩
    ArithmeticSource.omegaPresentation

#print axioms clockRoot
#print axioms clockOrders
#print axioms clockCeiling
#print axioms finiteSource
#print axioms omegaSource
end OrdinalAnalysisAdapters436.Registry
