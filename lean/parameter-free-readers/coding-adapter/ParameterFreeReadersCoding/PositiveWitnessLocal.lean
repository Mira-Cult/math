import ParameterFreeReadersCoding.PositiveWitnessSubstitution
import ParameterFreeReaders.BuchholzIDCandidateRules
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates

theorem readShiftPred (C : Formula) (v : NTerm) :
    read (shiftPred C) v=inst C v (fun n=>.var (n+1)) := by
  unfold read shiftPred
  rw [inst_param]
  rfl

/-- The witnessed local continuation is literally the ordinary local
Good formula, whichever arithmetic witness template was supplied.
No existential set selection is needed at local types. -/
theorem witnessedGoodLocal (s : RuntimeSymbols) (a : NamedTy) (ha : a.localType)
    (names ρ : Nat→Formula) (k : NTerm) (W : Formula) :
    witnessedGood s a names ρ k W=read (good s (localPred s names ρ a)) k := by
  unfold witnessedGood read
  rw [badWitnessLocal _ _ ha,←shiftLocal _ _ _ _ ha,readShiftPred,instGood]
  rfl

#print axioms witnessedGoodLocal
end ParameterFreeReaders.Buchholz.ID.Candidates
