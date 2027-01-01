import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleTaskTruth
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 2048
set_option warning.simp.otherHead false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates
@[local simp] theorem oracleEnvAtReady (oracle : Nat) (W C : Formula) (z : NTerm) :
    (envEvalOracle C oracle W.shiftParams (.var 0)).at z=envEvalOracle C oracle W z := by
  rw [Formula.at,envEvalOracleSubst,show W.shiftParams.subst (subLift (argSub z))=W from shiftedAt W z]
  rfl
@[local simp] theorem oracleEnvNegAtReady (oracle : Nat) (W C : Formula) (z : NTerm) :
    (envEvalOracle C oracle W.shiftParams (.var 0)).neg.at z=(envEvalOracle C oracle W z).neg := by
  rw [Formula.at,Formula.neg_subst,←Formula.at,oracleEnvAtReady]
@[local simp] theorem oracleEnvRenameReady (oracle : Nat) (W C : Formula) (z : NTerm) :
    (envEvalOracle C oracle W z).rename Nat.succ=envEvalOracle C oracle W.shiftParams (z.rename Nat.succ) := by
  rw [Formula.rename_as_subst,envEvalOracleSubst]
  have shiftW : W.subst (subLift (NTerm.var ∘ Nat.succ))=W.shiftParams := by
    rw [Formula.shiftParams,Formula.rename_as_subst]
    congr 1
    funext i; cases i <;> rfl
  rw [shiftW,←NTerm.rename_as_subst]
derive_ready_relative oracleEnvTransport
#print axioms oracleEnvTransport_ready
end ParameterFreeReaders.Buchholz.ID.ND
