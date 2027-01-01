import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyRelativeEndpoint
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyRelativeAssembly
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyRelativeCellUnique
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyCellTotalFromBranch
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
variable {B : Bank}
abbrev BranchTotalProducer (B : Bank) (history : PR 2) (op : PR 3) :=
  ∀ (parity:GraphParity (runtimeTruth history op)) (i j:Nat)
    (R:Formula) (hR:∀ n∈R.free,n<2)
    (hB:B.operator i=relationOperator i R)(hi:i<B.operators.length)
    (hN:B.operator j=accessibilityOperatorAt j ltSymbol)(hj:j<B.operators.length)
    (hLt:∀ x y,runtimeTruth history op ltSymbol [x,y]=true↔x<y)
    (hEq:∀ x y,runtimeTruth history op eqSymbol [x,y]=true↔x=y)(r k:NTerm),
    ReadyProof.D B history op [.row i r false] (branchTotal i ltSymbol R r k)
def completeRelativeOfBranch (history : PR 2) (op : PR 3) (bt : BranchTotalProducer B history op) :
    RelativeCompleteReady B history op where
  base := mkRelativeReady bt (fun i R hR r k x j z Γ d hj cell=>relativeCellLateR i R hR r k x j z Γ d hj cell)
  cellTotal := fun b r k=>relativeCellTotalFromBranchR b.parity _ b.rel b.relScope r k
      (bt b.parity _ _ b.rel b.relScope b.hB b.hi b.hN b.hj b.hLt b.hEq r k)
  cellUnique := fun b r k x y=>relativeCellUniqueR b.parity _ b.rel b.relScope b.hEq r k x y
      (relativeBranchUniqueR history op b.parity _ b.rel b.relScope b.hLt b.hEq)
  cellTransport := fun b r k x y=>⟨cellTransport _ ltSymbol eqSymbol b.rel b.relScope b.hEq r k x y,
      by apply cellTransport_ready⟩
#print axioms completeRelativeOfBranch
end ParameterFreeReaders.Buchholz.ID.ND
