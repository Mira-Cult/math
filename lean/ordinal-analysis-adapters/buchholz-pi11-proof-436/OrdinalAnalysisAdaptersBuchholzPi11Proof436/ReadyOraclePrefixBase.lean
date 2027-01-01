import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyNamedSource
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyDeriveRuntime
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.OracleRelativePackedPRA
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
set_option warning.simp.otherHead false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates PRSource
attribute [local simp] oraclePrefixAtJ oraclePrefixAtZ inst2_rename inst2_subst shiftCancel
@[local simp] theorem inst2IndexAtReady (Q : Formula) (x a : NTerm) (ρ : Nat→NTerm) :
    (inst2 Q (x.rename Nat.succ) (.var 0) (shiftAssignment ρ)).at a=inst2 Q x a ρ := by
  unfold Formula.at
  rw [inst2_subst,shiftCancel]
  congr 1
  funext i; exact shiftCancel _ _
@[local simp] theorem inst2ValueAtReady (Q : Formula) (j a : NTerm) (ρ : Nat→NTerm) :
    (inst2 Q (.var 0) (j.rename Nat.succ) (shiftAssignment ρ)).at a=inst2 Q a j ρ := by
  unfold Formula.at
  rw [inst2_subst,shiftCancel]
  congr 1
  funext i; exact shiftCancel _ _
@[local simp] theorem inst2IndexNegAtReady (Q : Formula) (x a : NTerm) (ρ : Nat→NTerm) :
    (inst2 Q (x.rename Nat.succ) (.var 0) (shiftAssignment ρ)).neg.at a=(inst2 Q x a ρ).neg := by
  rw [Formula.at,Formula.neg_subst,←Formula.at,inst2IndexAtReady]
@[local simp] theorem inst2ValueNegAtReady (Q : Formula) (j a : NTerm) (ρ : Nat→NTerm) :
    (inst2 Q (.var 0) (j.rename Nat.succ) (shiftAssignment ρ)).neg.at a=(inst2 Q a j ρ).neg := by
  rw [Formula.at,Formula.neg_subst,←Formula.at,inst2ValueAtReady]
derive_ready_runtime oraclePrefixAllElim
derive_ready_runtime oraclePrefixAllIntro
derive_ready_runtime entryTransportIndex
derive_ready_runtime entryTransportValue
end ParameterFreeReaders.Buchholz.ID.ND
