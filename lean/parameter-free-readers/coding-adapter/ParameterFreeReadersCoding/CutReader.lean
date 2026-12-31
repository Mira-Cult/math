import ParameterFreeReaders.FailureReader
import ParameterFreeReaders.StreamPaths
import ParameterFreeReadersCoding.ChronologicalSimulation
import ParameterFreeReadersCoding.BuchholzEnumeration

namespace ParameterFreeReaders.Buchholz
open Aperture.Bridge Aperture.Code ObjectID RowReaders RowRealizability CPS

/-- This is the actual fixed finite cut's numerical comparator and
its addressed read/successor/comparison roster. -/
def cutSource (m k : Nat) : List (PR 2) := [.zero,successorPR,presentationPR m k]
def CutLT (m k a b : Nat) : Prop := test (presentationPR m k) a b=1
def cutAddressedOp (m k : Nat) (g : Nat → Nat) : Op :=
  addressedOp (cutSource m k) (presentationPR m k) g 0

theorem cutRead (m k : Nat) (g : Nat → Nat) (i : Nat) :
    cutAddressedOp m k g 0 i 0=g i := rfl
theorem cutSucc (m k : Nat) (g : Nat → Nat) (i : Nat) :
    cutAddressedOp m k g 1 i 0=i+1 := by
  unfold cutAddressedOp addressedOp
  simp only [Nat.one_ne_zero,↓reduceIte]
  rw [dispatcherSource (cutSource m k) (presentationPR m k) 1 i 0 (by change 1<3; decide)]
  rfl

theorem cutCompare (m k : Nat) (g : Nat → Nat) (a b : Nat) :
    cutAddressedOp m k g 2 a b=test (presentationPR m k) a b := by
  unfold cutAddressedOp addressedOp
  simp only [show (2:Nat) ≠ 0 by decide,↓reduceIte]
  rw [dispatcherSource (cutSource m k) (presentationPR m k) 2 a b (by change 2<3; decide)]
  rfl

theorem cutCompareBit (m k a b : Nat) : test (presentationPR m k) a b=0 ∨
    test (presentationPR m k) a b=1 := by
  unfold presentationPR test
  simp only [runTwo,runOne]
  change test comparePR (unary (enumPR m k) a) (unary (enumPR m k) b)=0 ∨
    test comparePR (unary (enumPR m k) a) (unary (enumPR m k) b)=1
  rw [comparePRExact]
  cases beforeCode (unary (enumPR m k) a) (unary (enumPR m k) b) <;> simp

def CutTITy : Ty :=
  .arr (CReverse .nat (RowReaders.J .nat) FailureType) (.arr .nat (.arr .nat FailureType))

def trivialGuard : Nat → Candidate := fun _ v => v=.num 0

def CutTICandidate (m k : Nat) (g : Nat → Nat) : Candidate :=
  let op := cutAddressedOp m k g
  let R := FailureAnswer (CutLT m k) g
  let F := FailurePredicate op R g
  Arr op (CRev op trivialGuard (RelationCandidate op R (CutLT m k)) F)
    (NumAll op (fun v => Arr op (trivialGuard v) (F v)))

/-- The open finite-cut obligation is explicit at the type of
this structure: supply an actual TI program, with a checked finite
grade and its indexed realization for every addressed oracle. This
does not assume well-foundedness or any ordinal bound of a reader. -/
structure CutTIProgram (m k : Nat) where
  term : ParameterFreeReaders.Term
  level : LevelTyped m [] term CutTITy
  realizes : ∀ g, RealComp (cutAddressedOp m k g) (CutTICandidate m k g) term []

def CutTIProgram.reader {m k : Nat} (d : CutTIProgram m k) : ParameterFreeReaders.Term :=
  chronological (codesAt (cutSource m k).length) 0 (failureReader d.term (.num 0) 0 1 2)

theorem CutTIProgram.readerLevel {m k : Nat} (d : CutTIProgram m k) :
    LevelTyped m [] d.reader .nat :=
  chronologicalLevelTyped (failureReaderLevelTyped (natAtLevel m) .num d.level) _ _

theorem CutTIProgram.readerCorrect {m k : Nat} (d : CutTIProgram m k) (g : Nat → Nat) :
    ∃ i r, FirstFailure (presentationPR m k) g i r ∧
      Stream.Eval (Numeric.dispatch (combinedDispatcher (cutSource m k) (presentationPR m k))) g
        d.reader [] 0 (.num i) r := by
  obtain ⟨j,hj,hbad⟩ := failureReaderReal (cutAddressedOp m k g) (CutLT m k) g trivialGuard
    d.term (.num 0) 0 1 2 (cutRead m k g) (cutSucc m k g)
    (fun a b h => (cutCompare m k g a b).trans h)
    (fun a b h => by
      rw [cutCompare]
      rcases cutCompareBit m k a b with hz|ho
      · exact hz
      · exact False.elim (h ho))
    (fun i E => ⟨_,.num,rfl⟩) (d.realizes g)
  exact chronologicalCorrect (cutSource m k) (presentationPR m k) g 0
    (failureReader d.term (.num 0) 0 1 2) j hj hbad

#print axioms CutTIProgram.readerLevel
#print axioms CutTIProgram.readerCorrect

end ParameterFreeReaders.Buchholz

namespace ParameterFreeReaders.Buchholz
open Aperture.Bridge CPS

def cutReaderOp (m k : Nat) : Op :=
  Numeric.dispatch (combinedDispatcher (cutSource m k) (presentationPR m k))

/-- Actual finite draw transcript of a machine run, with every
administrative transition retained in the witnessing microstep path
but erased from the transcript itself. -/
def CutTIProgram.DrawPrefix {m k : Nat} (d : CutTIProgram m k) (xs : List Nat) : Prop :=
  ∃ g c, streamPrefix g xs.length=xs ∧
    Stream.Path (cutReaderOp m k) g (.eval d.reader [] .done) 0 c xs.length

def validCutPrefix (m k : Nat) (xs : List Nat) : Prop :=
  ∀ i, i+2<xs.length → CutLT m k ((xs[i+1]?).getD 0) ((xs[i]?).getD 0)

/-- The actual draw transcript tree of the compiled reader is
precisely the chronological prefix tree. A failing last pair is
admitted, but it admits no further draw. This does not postulate
faithfulness of the compiler or assume any rank equality. -/
theorem CutTIProgram.drawPrefixExact {m k : Nat} (d : CutTIProgram m k) (xs : List Nat) :
    d.DrawPrefix xs ↔ validCutPrefix m k xs := by
  constructor
  · rintro ⟨g,c,hxs,hpath⟩
    obtain ⟨i,r,hf,he⟩ := d.readerCorrect g
    have hterm := (Stream.evalTrace he .done).toPath
    have hlen : xs.length≤r := hterm.leTerminal hpath
    intro j hj
    have hpre : j<i := by have := hf.1; omega
    have hv := hf.2.2 j hpre
    unfold CutLT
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
    obtain ⟨i,r,hf,he⟩ := d.readerCorrect g
    have hlen : xs.length≤r := by
      apply Classical.byContradiction
      intro h
      have hi : i+2<xs.length := by have := hf.1; omega
      exact hf.2.1 (hpre i hi)
    obtain ⟨c,hc⟩ := (Stream.evalTrace he .done).toPath.at (Nat.zero_le _) hlen
    exact ⟨g,c,hxs,hc⟩

#print axioms CutTIProgram.drawPrefixExact

end ParameterFreeReaders.Buchholz
