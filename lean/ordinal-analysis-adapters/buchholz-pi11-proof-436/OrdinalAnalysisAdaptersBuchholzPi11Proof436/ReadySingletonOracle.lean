import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyReverseBuilders
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.OracleUnderReady
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 2048
set_option warning.simp.otherHead false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
attribute [local simp] singletonOracleAt canonicalOracleAt singletonBodyAt canonicalTaskRename
@[local simp] theorem canonicalTaskRootAtReady (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (x t : NTerm) :
    (canonicalTask i lt R (.var 0) 0 (x.rename Nat.succ)).at t=canonicalTask i lt R t 0 x := by
  rw [Formula.at,canonicalTaskSubst _ _ _ hR,shiftCancel];rfl
@[local simp] theorem canonicalTaskRootNegAtReady (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (x t : NTerm) :
    (canonicalTask i lt R (.var 0) 0 (x.rename Nat.succ)).neg.at t=(canonicalTask i lt R t 0 x).neg := by
  rw [Formula.at,Formula.neg_subst,←Formula.at,canonicalTaskRootAtReady _ _ _ hR]
derive_ready_relative canonicalTaskRootTransport
derive_ready_relative singletonOracleRead
derive_ready_relative singletonOracleIntro
variable {B : Bank}
theorem singletonOracleUnder_ready (history : PR 2) (op : PR 3) (parity : GraphParity (runtimeTruth history op))
    (i : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y) (v r : NTerm) :
    (singletonOracleUnder (B:=B) parity i ltSymbol eqSymbol R hR hEq v r).ready history op := by
  constructor <;> intro σ t <;> unfold singletonOracleUnder <;>
    repeat' first
    | strip_ready_cast
    | strip_ready_id
    | apply singletonOracleIntro_ready
    | apply singletonOracleRead_ready
    | simp [graphSubst,canonicalOracleParam _ _ _ hR,singletonOracleParam _ _ _ hR]
#print axioms singletonOracleUnder_ready
end ParameterFreeReaders.Buchholz.ID.ND
