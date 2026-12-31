import ParameterFreeReadersCoding.CutReader

namespace ParameterFreeReaders.Buchholz
open Aperture.Bridge Aperture.Code CPS

/-- A literal chronological reader with an indexed presentation.
The stream result is verified against the actual first failure; no
ordinal or rank premise is required for its transcript theorem. -/
structure ChronologicalReader (p : PR 2) (m : Nat) where
  term : ParameterFreeReaders.Term
  op : Op
  level : LevelTyped m [] term .nat
  correct : ∀ g : Nat → Nat, ∃ i r, FirstFailure p g i r ∧
    Stream.Eval op g term [] 0 (.num i) r

/-- Actual finite draw transcript of a machine run, with every
administrative transition retained in the witnessing microstep path
but erased from the transcript itself. -/
def ChronologicalReader.DrawPrefix {m : Nat} {p : PR 2} (d : ChronologicalReader p m) (xs : List Nat) : Prop :=
  ∃ g c, streamPrefix g xs.length=xs ∧
    Stream.Path d.op g (.eval d.term [] .done) 0 c xs.length

def validReaderPrefix (p : PR 2) (xs : List Nat) : Prop :=
  ∀ i, i+2<xs.length → test p ((xs[i+1]?).getD 0) ((xs[i]?).getD 0)=1

/-- The actual draw transcript tree of the compiled reader is
precisely the chronological prefix tree. A failing last pair is
admitted, but it admits no further draw. This does not postulate
faithfulness of the compiler or assume any rank equality. -/
theorem ChronologicalReader.drawPrefixExact {m : Nat} {p : PR 2} (d : ChronologicalReader p m) (xs : List Nat) :
    d.DrawPrefix xs ↔ validReaderPrefix p xs := by
  constructor
  · rintro ⟨g,c,hxs,hpath⟩
    obtain ⟨i,r,hf,he⟩ := d.correct g
    have hterm := (Stream.evalTrace he .done).toPath
    have hlen : xs.length≤r := hterm.leTerminal hpath
    intro j hj
    have hpre : j<i := by have := hf.1; omega
    have hv := hf.2.2 j hpre
    rw [←hxs,prefixLookup g xs.length (j+1) (by omega),prefixLookup g xs.length j (by omega)]
    exact hv
  · intro hpre
    let g := fun (i : Nat) => (xs[i]?).getD 0
    have hxs : streamPrefix g xs.length=xs := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i<xs.length
      · rw [prefixLookup g xs.length i hi]
        cases he : xs[i]? with
        | none =>
          have hnone := (List.getElem?_eq_none_iff).mp he
          omega
        | some n => simp [g,he]
      · rw [List.getElem?_eq_none (by rw [prefixLength]; omega),List.getElem?_eq_none (by omega)]
    obtain ⟨i,r,hf,he⟩ := d.correct g
    have hlen : xs.length≤r := by
      apply Classical.byContradiction
      intro h
      have hi : i+2<xs.length := by have := hf.1; omega
      exact hf.2.1 (hpre i hi)
    obtain ⟨c,hc⟩ := (Stream.evalTrace he .done).toPath.at (Nat.zero_le _) hlen
    exact ⟨g,c,hxs,hc⟩

def CutTIProgram.chronologicalReader {m k : Nat} (d : CutTIProgram m k) :
    ChronologicalReader (presentationPR m k) m :=
  ⟨d.reader,cutReaderOp m k,d.readerLevel,d.readerCorrect⟩

#print axioms ChronologicalReader.drawPrefixExact

end ParameterFreeReaders.Buchholz
