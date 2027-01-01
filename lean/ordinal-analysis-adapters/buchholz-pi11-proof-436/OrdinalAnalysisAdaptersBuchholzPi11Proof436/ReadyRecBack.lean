import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyRecRoster
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
variable {B : Bank}
attribute [local simp] instRename compRename PRSource.graphRename PRSource.graphBody retOK_rename
attribute [local simp] NTerm.rename_comp Nat.succ_eq_add_one
theorem Closure.recZGoodCore_ready (history : PR 2) (p : PR 3) (i st : Nat) (A : Formula)
    (n e k r : NTerm) (ρ : Nat→NTerm)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length)
    (hc : ClosureReady history p i hB) :
    PRAReady history p (Closure.recZGoodCore history p i st A n e k r ρ hB hi) := by
  unfold Closure.recZGoodCore
  apply goodIntro_ready
  try simp only [id]
  strip_ready_cast
  · simp [instRename,compRename,PRSource.graphRename] <;> repeat' constructor
  · apply withGraph_ready
    try simp only [id]
    strip_ready_cast
    · simp [instRename,compRename,PRSource.graphRename,PRSource.graphBody,retOK_rename,NTerm.rename] <;> repeat' constructor
    · apply useBack_ready
      · apply PRAReady.recZBack; exact hc
      · apply compElim_ready
        · apply ND.hyp_ready
        · apply useRoster_ready
          · apply Closure.recSGoodCore_ready; exact hc
          · simp only [DerivationRoster.ready]
            exact ⟨ND.hyp_ready _ _ _,ND.hyp_ready _ _ _,ND.hyp_ready _ _ _,True.intro⟩
      · intro q hq
        apply ND.hyp_ready

theorem Closure.recNGoodCore_ready (history : PR 2) (p : PR 3) (i zz st : Nat) (A : Formula)
    (e k q : NTerm) (ρ : Nat→NTerm)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length)
    (hc : ClosureReady history p i hB) :
    PRAReady history p (Closure.recNGoodCore history p i zz st A e k q ρ hB hi) := by
  unfold Closure.recNGoodCore
  apply goodIntro_ready
  try simp only [id]
  strip_ready_cast
  · simp [instRename,compRename,PRSource.graphRename,recNumeralPred,NTerm.rename] <;> repeat' constructor
  · apply withGraph_ready
    try simp only [id]
    strip_ready_cast
    · simp [instRename,compRename,PRSource.graphRename,PRSource.graphBody,retOK_rename,NTerm.rename] <;> repeat' constructor
    · apply withGraph_ready
      try simp only [id]
      strip_ready_cast
      · simp [instRename,compRename,PRSource.graphRename,PRSource.graphBody,retOK_rename,NTerm.rename] <;> repeat' constructor
      · apply useBack_ready
        · apply PRAReady.recNBack; exact hc
        · apply compElim_ready
          · apply ND.hyp_ready
          · apply useRoster_ready
            · apply Closure.recZGoodCore_ready; exact hc
            · simp only [DerivationRoster.ready]
              exact ⟨ND.hyp_ready _ _ _,ND.hyp_ready _ _ _,ND.hyp_ready _ _ _,True.intro⟩
        · intro a ha
          split
          · subst a
            apply ND.weaken_ready
            exact PRAReady.numeralPayloadGraph _ _ _ _
          · apply ND.hyp_ready

#print axioms Closure.recNGoodCore_ready
end ParameterFreeReaders.Buchholz.ID.Candidates
