import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyRelativeBranchInvariantR
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RelativeBranchTransportReady
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
open ReadyProof
variable {B:Bank}

def branchIndexTransportR (history:PR 2)(op:PR 3)(i:Nat)(R:Formula)(hR:∀ n∈R.free,n<2)
    (hEq:∀ x y,runtimeTruth history op eqSymbol [x,y]=true↔x=y)(r j k x:NTerm):
    ReadyProof.S B history op [branchValue i ltSymbol R r k x,(branchValue i ltSymbol R r j x).neg,.arith eqSymbol [j,k] false]:=
  wrapS (branchIndexTransport i ltSymbol eqSymbol R hR hEq r j k x) (branchIndexTransport_ready history op i R hR hEq r j k x)

def relativeBranchUniqueR (history:PR 2)(op:PR 3)(parity:GraphParity (runtimeTruth history op))(i:Nat)(R:Formula)
    (hR:∀ n∈R.free,n<2)(hLt:∀ x y,runtimeTruth history op ltSymbol [x,y]=true↔x<y)
    (hEq:∀ x y,runtimeTruth history op eqSymbol [x,y]=true↔x=y)(r j x y:NTerm):
    ReadyProof.D B history op [branchValue i ltSymbol R r j x,branchValue i ltSymbol R r j y] (.arith eqSymbol [x,y] true):=
  wrap (relativeBranchUnique parity i ltSymbol eqSymbol R hR hLt hEq r j x y)
    (relativeBranchUnique_ready history op parity i R hR hLt hEq r j x y)

def tableAgreeElimR (history:PR 2)(op:PR 3)(i : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r k x j y z : NTerm) (Γ : Sequent)
    (d : ReadyProof.D B history op Γ (tableAgreement i ltSymbol R r k x))
    (hj : ReadyProof.D B history op Γ (.arith ltSymbol [j,k.succ] true))
    (hy : ReadyProof.D B history op Γ (branchValue i ltSymbol R r j y))
    (hz : ReadyProof.D B history op Γ (graphAtom pathLookupPR [y,j] z)) :
    ReadyProof.D B history op Γ (graphAtom pathLookupPR [x,j] z) := by
  have d₁:=ReadyProof.allElim j d
  rw [tableAgreementAt _ _ _ hR] at d₁
  have d₂:=ReadyProof.allElim y (ReadyProof.impElim d₁ hj)
  rw [tableValueAtY _ _ _ hR] at d₂
  have d₃:=ReadyProof.allElim z d₂
  rw [tableValueAtZ _ _ _ hR] at d₃
  exact ReadyProof.impElim (ReadyProof.impElim d₃ hy) hz


#print axioms relativeBranchUniqueR
#print axioms tableAgreeElimR
end ParameterFreeReaders.Buchholz.ID.ND
