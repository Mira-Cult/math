import OrdinalAnalysisAdaptersClosedOpeningSpectrum436.ZeroReaderScript
import OrdinalAnalysisAdaptersClosedOpeningSpectrum436.ZeroReaderUpper
import ArrowFloorOrdinal
namespace ParameterFreeReaders.ZeroReader
open ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders.Stream ParameterFreeReaders.VeblenWitness
open ParameterFreeReaders.PhysicalPlacement
open Aperture.Graded.ArrowFloor Aperture.Bridge
open NativeQuery.TreeOrdinalInterpretation Ordinal
open scoped Ordinal
set_option autoImplicit false
noncomputable section

def scriptSource (m : Nat) : ParameterFreeReaders.Term :=
  .app (Suspended.read (script m)) (.num 0)

def scriptTyping (m : Nat) : SimpleTyped [] (scriptSource m) .nat :=
  .app (Suspended.readTyped (script m)) (.num 0)

theorem scriptLevel (m : Nat) : LevelTyped 0 [] (scriptSource m) .nat :=
  (scriptTyping m).originalLevel

theorem scriptSourceEval (op : Op) (m : Nat) (g : Nat→Nat) (q : Nat) :
    Eval op g (scriptSource m) [] q (.num 0) (treeEnd ((script m).eval ()) g q) := by
  obtain ⟨v,hv,hr⟩:=Suspended.readRep op (script m) (e:=[]) (η:=()) rfl g q
  exact .app hv .num (hr g q)

theorem scriptQueryTree (op : Op) (m : Nat) :
    actualQueryTree op (closedReader_accessible (scriptLevel m).typed op) = (script m).eval () := by
  apply queryTreeExt
  intro g
  have h := Trace.queryTreeEnd (evalTrace (scriptSourceEval op m g 0) .done)
    (closedReader_accessible (scriptLevel m).typed op)
  rw [queryTreeDone] at h
  simpa [treeEndCount,treeEnd] using h

def scriptReader (m : Nat) : LevelReader 0 :=
  ⟨.zero,scriptSource m,scriptLevel m⟩

theorem scriptReaderRank (m : Nat) :
    (scriptReader m).queryRank = towerFrom (m+1) 1 := by
  unfold LevelReader.queryRank scriptReader
  rw [scriptQueryTree,←nativeRankRead,scriptRank]

theorem zeroReaderQuerySpectrum :
    (⨆ r : LevelReader 0,r.queryRank)=ε₀ := by
  apply le_antisymm zeroQueryUpper
  rw [← towerCofinal]
  apply Ordinal.iSup_le
  intro m
  rw [←scriptReaderRank]
  exact Ordinal.le_iSup _ (scriptReader m)

theorem zeroReaderFullSpectrum :
    (⨆ r : LevelReader 0,r.fullRank)=ε₀ := by
  apply le_antisymm zeroFullUpper
  rw [← zeroReaderQuerySpectrum]
  exact Ordinal.iSup_le (fun r=>r.queryLeFull.trans (Ordinal.le_iSup _ r))

theorem zeroReaderHistorySpectrum :
    (⨆ r : LevelReader 0,r.historyType)=ε₀ := by
  apply le_antisymm zeroHistoryUpper
  rw [← zeroReaderFullSpectrum]
  exact Ordinal.iSup_le (fun r=>r.fullLtHistory.le.trans (Ordinal.le_iSup _ r))

#print axioms scriptSourceEval
#print axioms scriptQueryTree
#print axioms scriptReaderRank
#print axioms zeroReaderQuerySpectrum
#print axioms zeroReaderFullSpectrum
#print axioms zeroReaderHistorySpectrum
end
end ParameterFreeReaders.ZeroReader
