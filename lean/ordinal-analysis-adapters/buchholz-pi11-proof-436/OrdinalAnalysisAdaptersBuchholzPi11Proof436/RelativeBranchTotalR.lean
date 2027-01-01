import OrdinalAnalysisAdaptersBuchholzPi11Proof436.PathTotalStepR
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.PathTotalZeroR
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.BranchTotalWithReady
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge PRSource
open Candidates (runtimeTruth ltSymbol eqSymbol)
variable {B : Bank}
def relativePathTotalR (history : PR 2) (op : PR 3)
    (parity : GraphParity (runtimeTruth history op)) (i j : Nat)
    (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hB : B.operator i=relationOperator i R) (hi : i<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j ltSymbol) (hj : j<B.operators.length)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y)
    (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y) (k r : NTerm) :
    ReadyProof.S B history op [pathTotal i ltSymbol R k r] := by
  let F := pathTotal i ltSymbol R (.var 0) (r.rename Nat.succ)
  have he (x : NTerm) : F.at x=pathTotal i ltSymbol R x r := by
    unfold F Formula.at
    rw [pathTotalSubst _ _ _ hR,shiftCancel]; rfl
  have hStep : F.shiftParams.at (.var 0 : NTerm).succ=pathTotal i ltSymbol R (.var 0 : NTerm).succ (r.rename Nat.succ) := by
    unfold F Formula.shiftParams Formula.at
    rw [pathTotalRename _ _ _ hR,pathTotalSubst _ _ _ hR]
    cases r <;> rfl
  rw [←he]
  apply inductionTotalR F k
  · rw [he]
    exact pathTotalZeroR history op parity i R hR hLt hEq r
  · rw [hStep]
    exact ReadyProof.weakenS (by simp [Sequent.Sub,F]) (pathTotalStepR history op parity i j R hR hB hi hN hj hLt hEq (.var 0) (r.rename Nat.succ))

def relativeBranchTotalR (history : PR 2) (op : PR 3)
    (parity : GraphParity (runtimeTruth history op)) (i j : Nat)
    (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hB : B.operator i=relationOperator i R) (hi : i<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j ltSymbol) (hj : j<B.operators.length)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y)
    (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y) (r k : NTerm) :
    ReadyProof.D B history op [.row i r false] (branchTotal i ltSymbol R r k) := by
  let path := relativePathTotalR history op parity i j R hR hB hi hN hj hLt hEq k r
  exact ReadyProof.wrap (relativeBranchTotalWith parity i ltSymbol R hR hLt r k path.val)
    (relativeBranchTotalWith_ready history op parity i R hR hLt r k path.val path.property)
#print axioms relativePathTotalR
#print axioms relativeBranchTotalR
end ParameterFreeReaders.Buchholz.ID.ND
