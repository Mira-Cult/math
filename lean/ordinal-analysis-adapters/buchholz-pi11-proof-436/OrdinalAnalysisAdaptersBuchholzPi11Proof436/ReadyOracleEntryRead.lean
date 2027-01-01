import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleKey
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyDeriveRelativeEarly
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
set_option warning.simp.otherHead false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge
attribute [local simp] analyticEntryInst taggedEntryRename taggedEntrySubst shiftedAt shiftCancel
@[local simp] theorem taggedEnvAtReady (eq oracle : Nat) (W F : Formula) (t z u : NTerm) :
    (taggedEntry eq oracle W.shiftParams F (.var 0) (t.rename Nat.succ) (z.rename Nat.succ)).at u=
      taggedEntry eq oracle W F u t z := by
  rw [Formula.at,taggedEntrySubst,shiftedAt,shiftCancel,shiftCancel]
  rfl
@[local simp] theorem taggedTagAtReady (eq oracle : Nat) (W F : Formula) (e z u : NTerm) :
    (taggedEntry eq oracle W.shiftParams F (e.rename Nat.succ) (.var 0) (z.rename Nat.succ)).at u=
      taggedEntry eq oracle W F e u z := by
  rw [Formula.at,taggedEntrySubst,shiftedAt,shiftCancel,shiftCancel]
  rfl
@[local simp] theorem taggedEnvNegAtReady (eq oracle : Nat) (W F : Formula) (t z u : NTerm) :
    (taggedEntry eq oracle W.shiftParams F (.var 0) (t.rename Nat.succ) (z.rename Nat.succ)).neg.at u=
      (taggedEntry eq oracle W F u t z).neg := by rw [Formula.at,Formula.neg_subst,←Formula.at,taggedEnvAtReady]
@[local simp] theorem taggedTagNegAtReady (eq oracle : Nat) (W F : Formula) (e z u : NTerm) :
    (taggedEntry eq oracle W.shiftParams F (e.rename Nat.succ) (.var 0) (z.rename Nat.succ)).neg.at u=
      (taggedEntry eq oracle W F e u z).neg := by rw [Formula.at,Formula.neg_subst,←Formula.at,taggedTagAtReady]
derive_ready_relative_early taggedEnvTransport
derive_ready_relative_early taggedTagTransport
derive_ready_relative_early analyticEntryRead
#print axioms analyticEntryRead_ready
end ParameterFreeReaders.Buchholz.ID.ND
