import ParameterFreeReadersCoding.ProofSafetyGround
import ParameterFreeReadersCoding.SimpleReaderConfig
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB
variable {B : Bank}
theorem terminalGood_safe (history : PR 2) (p : PR 3) (i : Nat) (C : Formula) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (allow : Nat→Bool) :
    (terminalGood history p i C ρ hB hi).leastAllowed allow=true := by
  unfold terminalGood
  apply goodIntro_safe
  apply ND.theoremIn_safe
  apply terminalDone_safe
attribute [simp] terminalGood_safe

theorem SimpleTyped.configSource_num_safe (h : PR 2) (p : PR 3) (i n : Nat)
  (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
  (allow : Nat→Bool) :
  ((SimpleTyped.num (Γ:=[]) n).configSource h p i hB hi).leastAllowed allow=true := by
  unfold SimpleTyped.configSource
  simp only [id]
  apply ND.impElim_safe
  · apply ND.allElim_safe
    apply compElim_safe
    · simp only [SimpleTyped.source]
      apply ND.weaken_safe
      apply numeralFundamental_safe
    · apply terminalGood_safe
  · apply ND.theoremIn_safe
    rfl
theorem SimpleTyped.configSource_draw_safe (h : PR 2) (p : PR 3) (i : Nat)
  (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
  (allow : Nat→Bool) :
  ((SimpleTyped.draw (Γ:=[])).configSource h p i hB hi).leastAllowed allow=true := by
  unfold SimpleTyped.configSource
  simp only [id]
  apply ND.impElim_safe
  · apply ND.allElim_safe
    apply compElim_safe
    · simp only [SimpleTyped.source]
      apply ND.weaken_safe
      apply drawCompFundamental_safe
    · apply terminalGood_safe
  · apply ND.theoremIn_safe
    rfl
#print axioms SimpleTyped.configSource_num_safe
#print axioms SimpleTyped.configSource_draw_safe
end ParameterFreeReaders.Buchholz.ID.Candidates
