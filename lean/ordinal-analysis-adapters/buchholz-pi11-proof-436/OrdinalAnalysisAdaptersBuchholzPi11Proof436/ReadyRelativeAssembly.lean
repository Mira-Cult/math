import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyRelativeTableInvariantR
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
open ReadyProof
variable {B:Bank}{history:PR 2}{op:PR 3}

set_option linter.unusedVariables false in
/-- Only the two actual remaining relative proof producers are supplied.
The adjacent-edge and entire table invariant are built here from proved
agreement, literal arithmetic, and logical induction. -/
def mkRelativeReady
    (total : ∀ (parity:GraphParity (runtimeTruth history op)) (i j:Nat)
      (R:Formula) (hR:∀ n∈R.free,n<2)
      (hB:B.operator i=relationOperator i R)(hi:i<B.operators.length)
      (hN:B.operator j=accessibilityOperatorAt j ltSymbol)(hj:j<B.operators.length)
      (hLt:∀ x y,runtimeTruth history op ltSymbol [x,y]=true↔x<y)
      (hEq:∀ x y,runtimeTruth history op eqSymbol [x,y]=true↔x=y)(r k:NTerm),
      ReadyProof.D B history op [.row i r false] (branchTotal i ltSymbol R r k))
    (late : ∀ (i:Nat)(R:Formula)(hR:∀ n∈R.free,n<2)(r k x j z:NTerm)(Γ:Sequent)
      (d:ReadyProof.D B history op Γ (tableAgreement i ltSymbol R r k x))
      (hj:ReadyProof.D B history op Γ (.arith ltSymbol [j,k.succ] true))
      (cell:ReadyProof.D B history op Γ (tableCell i ltSymbol R r j z)),
      ReadyProof.D B history op Γ (graphAtom pathLookupPR [x,j] z)):
    RelativeReady B history op where
  branchTotal:=total
  branchStep:=fun parity i R hR hLt hEq =>
    relativeBranchStepR history op parity i R hR hLt hEq (relativeBranchUniqueR history op parity i R hR hLt hEq)
  tableInvariant:=fun parity i j R hR hB hi hN hj hLt hEq edgeAppend =>
    relativeTableInvariantR history op parity i R hR
      (total parity i j R hR hB hi hN hj hLt hEq)
      (relativeBranchStepR history op parity i R hR hLt hEq (relativeBranchUniqueR history op parity i R hR hLt hEq))
      hLt hEq edgeAppend
  cellLate:=late

#print axioms mkRelativeReady
end ParameterFreeReaders.Buchholz.ID.ND
