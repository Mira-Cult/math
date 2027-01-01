import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RuntimeShapePRA
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
attribute [local simp] instRename compRename PRSource.graphRename retOK_rename PRSource.graphBody
attribute [local simp] NTerm.rename_comp Nat.succ_eq_add_one instShiftAt entryAt entryRename bodyHypAt bodyHypRename envHypAt numeralPredAt
@[local simp] theorem evalRenameLocalReady (s : RuntimeSymbols) (t e k : NTerm) (r : Nat→Nat) :
    (evalOK s t e k).rename r=evalOK s (t.rename r) (e.rename r) (k.rename r) := by
  rw [Formula.rename_as_subst,evalOK_subst]
  rfl
@[local simp] theorem callRenameLocalReady (s : RuntimeSymbols) (v a k : NTerm) (r : Nat→Nat) :
    (callOK s v a k).rename r=callOK s (v.rename r) (a.rename r) (k.rename r) := by
  rw [Formula.rename_as_subst,callOK_subst]
  rfl
derive_ready entryElim
derive_ready entryIntro
derive_ready entryConsZeroCore
derive_ready entryConsSuccCore
derive_ready bodyHypElim
derive_ready Closure.lambdaValueCore
derive_ready Closure.lambdaFundamentalCore
derive_ready Closure.variableFundamentalCore
derive_ready Closure.numeralFundamental
derive_ready Closure.drawCompFundamental
derive_ready Closure.primRightGoodCore
derive_ready Closure.primRightGood
derive_ready Closure.primLeftGoodCore
derive_ready Closure.primLeftGood
derive_ready Closure.primFundamentalCore
#print axioms Closure.primFundamentalCore_ready
end ParameterFreeReaders.Buchholz.ID.Candidates
