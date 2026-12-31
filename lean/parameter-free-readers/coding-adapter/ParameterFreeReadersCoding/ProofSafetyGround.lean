import ParameterFreeReadersCoding.ProofSafetyComposition
import ParameterFreeReadersCoding.NumeralCandidateRule
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB
variable {B : Bank}
theorem numeralFundamental_safe (history : PR 2) (p : PR 3) (i n : Nat) (e : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (allow : Nat→Bool) :
    (numeralFundamental history p i n e ρ hB hi).leastAllowed allow=true := by
  unfold numeralFundamental
  apply compIntro_safe
  simp only [id]
  apply useBack_safe
  · exact numeralBack_safe _ _ _ _ _ _ _ _ _
  · apply goodElim_safe
    · apply ND.hyp_safe
    · strip_proof_cast
      · simp [numeralPredAt]
      · apply ND.theoremIn_safe
        rfl
  · intro a ha
    exact False.elim (List.not_mem_nil ha)
attribute [simp] numeralFundamental_safe

theorem drawCompFundamental_safe (history : PR 2) (p : PR 3) (i : Nat) (e : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (allow : Nat→Bool) :
    (drawCompFundamental history p i e ρ hB hi).leastAllowed allow=true := by
  unfold drawCompFundamental
  apply compIntro_safe
  simp only
  strip_proof_cast
  · simp [goodNumeralAt]
  · simp only [StandardProof.leastAllowed]
    apply drawFundamental_safe
attribute [simp] drawCompFundamental_safe
#print axioms numeralFundamental_safe
#print axioms drawCompFundamental_safe
end ParameterFreeReaders.Buchholz.ID.Candidates
