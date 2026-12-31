import ParameterFreeReadersRank.CompiledCutRank
import ParameterFreeReadersCoding.OmegaCut

namespace ParameterFreeReaders.Buchholz
open OrdinalAnalysis

theorem omegaCutRelEq : CutLT 0 1 = ((· < ·) : Nat → Nat → Prop) := by
  funext a b
  exact propext (omegaCutCompare a b)

theorem omegaCutWellOrder : IsWellOrder Nat (CutLT 0 1) := by
  rw [omegaCutRelEq]
  infer_instance

def omegaCutRelIso : CutLT 0 1 ≃r ((· < ·) : Nat → Nat → Prop) where
  toEquiv := Equiv.refl _
  map_rel_iff' := fun {a b} => (omegaCutCompare a b).symm

theorem omegaCutType :
    let := omegaCutWellOrder
    Ordinal.type (CutLT 0 1)=Ordinal.omega0 := by
  let := omegaCutWellOrder
  rw [← Ordinal.type_nat_lt]
  exact omegaCutRelIso.ordinalType_congr

theorem omegaCutActualWF : WellFounded omegaCutProgram.actualStep :=
  omegaCutProgram.actualRelation ▸ ReadingAdversary.correct_wf
    (Chronological.correct (CutLT 0 1) omegaCutWellOrder.wf)

/-- Exact ordinal rank of the actual materialized grade-zero
compiled reader for the first conventional Buchholz cut. -/
theorem omegaCutActualRank :
    let : WellFounded omegaCutProgram.actualStep := omegaCutActualWF
    WellFounded.rank omegaCutProgram.actualStep []=Ordinal.omega0 := by
  let wf := omegaCutActualWF
  let := omegaCutWellOrder
  have transport {r s : (Chronological.problem (CutLT 0 1)).Transcript → 
      (Chronological.problem (CutLT 0 1)).Transcript → Prop}
      (h : r=s) (hr : WellFounded r) (hs : WellFounded s) :
      @WellFounded.rank _ r hr []=@WellFounded.rank _ s hs [] := by
    cases h
    rfl
  let hc := ReadingAdversary.correct_wf
    (Chronological.correct (CutLT 0 1) omegaCutWellOrder.wf)
  have h := OrdinalAnalysisMathlib.ReadingRanks.chronological (CutLT 0 1)
    (by rw [omegaCutType])
  exact (transport omegaCutProgram.actualRelation wf hc).trans (h.trans omegaCutType)

#print axioms omegaCutActualRank

end ParameterFreeReaders.Buchholz
