import ParameterFreeReadersPhysicalRank.CPS.PRStream
import ParameterFreeReadersCoding.PositiveCutReader

namespace ParameterFreeReaders.Buchholz
open Aperture Aperture.Pure Aperture.Pure.LazyCPS Aperture.Bridge
set_option autoImplicit false

/-- The actual primitive recursive dispatcher of the original
chronological positive-cut reader, including its store operations. -/
def positiveDispatchPR (m k : Nat) : PR 3 :=
  CPS.combinedDispatcher (positiveSource m k) (presentationPR m k)

theorem positiveDispatchExact (m k : Nat) :
    PRSource.literalOp (positiveDispatchPR m k) = positiveReaderOp m k := rfl

def positiveCPS (m k : Nat) (hm : 0<m) : Pure.T :=
  LazyCPS.code (PRSource.elaborate (positiveDispatchPR m k) (positiveReader m k hm))
    Pure.T.var (.lam .z)

/-- First failed original presentation comparison gives exactly the
same reply count for the pure CPS translation of the actual reader.
No new oracle, source proof roster or extra stream reads. -/
theorem positiveCPSFirstFailure (m k : Nat) (hm : 0<m) (hk : 0<k) (g : Nat→Nat) :
    ∃ i r, CPS.FirstFailure (presentationPR m k) g i r ∧
      Trace g (positiveCPS m k hm) 0 .z r := by
  obtain ⟨i,r,hf,he⟩ := positiveReaderCorrect m k hm hk g
  exact ⟨i,r,hf,PRSource.sourcePureTrace (p:=positiveDispatchPR m k) he⟩

def cutDispatchPR (m k : Nat) : PR 3 :=
  CPS.combinedDispatcher (cutSource m k) (presentationPR m k)

theorem cutDispatchExact (m k : Nat) :
    PRSource.literalOp (cutDispatchPR m k) = cutReaderOp m k := rfl

def cutCPS {m k : Nat} (d : CutTIProgram m k) : Pure.T :=
  LazyCPS.code (PRSource.elaborate (cutDispatchPR m k) d.reader) Pure.T.var (.lam .z)

theorem cutCPSFirstFailure {m k : Nat} (d : CutTIProgram m k) (g : Nat→Nat) :
    ∃ i r, CPS.FirstFailure (presentationPR m k) g i r ∧ Trace g (cutCPS d) 0 .z r := by
  obtain ⟨i,r,hf,he⟩ := d.readerCorrect g
  exact ⟨i,r,hf,PRSource.sourcePureTrace (p:=cutDispatchPR m k) he⟩

#print axioms positiveDispatchExact
#print axioms positiveCPSFirstFailure
#print axioms cutDispatchExact
#print axioms cutCPSFirstFailure
end ParameterFreeReaders.Buchholz
