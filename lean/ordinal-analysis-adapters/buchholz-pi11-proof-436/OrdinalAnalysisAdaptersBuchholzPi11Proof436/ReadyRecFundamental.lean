import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyRecBack
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
variable {B : Bank}
attribute [local simp] instRename compRename PRSource.graphRename PRSource.graphBody retOK_rename evalOK_rename
theorem Closure.recFundamentalCore_ready (history : PR 2) (p : PR 3) (i n z st : Nat) (A : Formula)
    (e : NTerm) (ρ : Nat→NTerm)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length)
    (hc : ClosureReady history p i hB) :
    PRAReady history p (Closure.recFundamentalCore history p i n z st A e ρ hB hi) := by
  unfold Closure.recFundamentalCore
  apply compIntro_ready
  try simp only [id]
  strip_ready_cast
  · simp [compRename] <;> repeat' constructor
  · apply withGraph_ready
    try simp only [id]
    strip_ready_cast
    · simp [instRename,compRename,PRSource.graphRename,PRSource.graphBody,evalOK_rename,NTerm.rename] <;> repeat' constructor
    · apply useBack_ready
      · apply PRAReady.recEvalBack; exact hc
      · apply compElim_ready
        · apply ND.hyp_ready
        · apply useRoster_ready
          · apply Closure.recNGoodCore_ready; exact hc
          · simp only [DerivationRoster.ready]
            exact ⟨ND.hyp_ready _ _ _,ND.hyp_ready _ _ _,ND.hyp_ready _ _ _,ND.hyp_ready _ _ _,True.intro⟩
      · intro q hq
        rcases List.mem_singleton.mp hq with rfl
        apply ND.hyp_ready
#print axioms Closure.recFundamentalCore_ready
end ParameterFreeReaders.Buchholz.ID.Candidates
