import ParameterFreeReadersPhysicalRank.CPS.DispatcherIRAdmission
import ParameterFreeReadersPhysicalRank.CPS.PositiveTrace

namespace ParameterFreeReaders.PhysicalPlacement
open Aperture.Graded.Port Aperture.Bridge Aperture.Pure.LazyCPS
set_option autoImplicit false

/-- Actual closed typed original source admits a checked annotated
Church elaboration with exactly its literal PR3 erased semantics. -/
theorem typedNumericChurch (p : PR 3) {m : Nat} {t : Term}
    (h : LevelTyped m [] t .nat) :
    ∃ ir : IR, ir.erase []=some t ∧ ir.sourceChecked m 0 [] ∧
      (churchWithDispatcher p ir).form=N ∧
      (churchWithDispatcher p ir).checkedCore true m 0 false [.port] ∧
      eraseCBV [] (churchWithDispatcher p ir)=some (PRSource.elaborate p t) := by
  obtain ⟨ir,he,hf,hc⟩ := annotateClosedNumeric h
  exact ⟨ir,he,hc,(churchDispatchForm _ _ _ _).trans hf,churchWithDispatcherChecked _ _ _ hc,
    churchWithDispatcherErase _ _ _ he⟩

open ParameterFreeReaders.Buchholz in
theorem positiveReaderChurch (m k : Nat) (hm : 0<m) :
    ∃ ir : IR, ir.erase []=some (positiveReader m k hm) ∧ ir.sourceChecked m 0 [] ∧
      (churchWithDispatcher (positiveDispatchPR m k) ir).form=N ∧
      (churchWithDispatcher (positiveDispatchPR m k) ir).checkedCore true m 0 false [.port] ∧
      eraseCBV [] (churchWithDispatcher (positiveDispatchPR m k) ir)=
        some (PRSource.elaborate (positiveDispatchPR m k) (positiveReader m k hm)) :=
  typedNumericChurch _ (positiveReaderLevel m k hm)

open ParameterFreeReaders.Buchholz in
theorem cutReaderChurch {m k : Nat} (d : CutTIProgram m k) :
    ∃ ir : IR, ir.erase []=some d.reader ∧ ir.sourceChecked m 0 [] ∧
      (churchWithDispatcher (cutDispatchPR m k) ir).form=N ∧
      (churchWithDispatcher (cutDispatchPR m k) ir).checkedCore true m 0 false [.port] ∧
      eraseCBV [] (churchWithDispatcher (cutDispatchPR m k) ir)=
        some (PRSource.elaborate (cutDispatchPR m k) d.reader) :=
  typedNumericChurch _ d.readerLevel

#print axioms typedNumericChurch
#print axioms positiveReaderChurch
#print axioms cutReaderChurch
end ParameterFreeReaders.PhysicalPlacement
