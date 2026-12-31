import ParameterFreeReaders.BuchholzWordTerms
import ParameterFreeReadersCoding.BuchholzComparison
import ParameterFreeReadersCoding.PackedWordAlgebra

namespace ParameterFreeReaders.Buchholz
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code

def principalCode (p : Principal) : Nat := encode p.1 (code p.2)
def lettersCode (t : Term) : List Nat := (letters t).map principalCode

theorem lettersLength (t : Term) : (lettersCode t).length≤code t := by
  induction t with
  | zero => exact Nat.le_refl _
  | cons i a t _ ih =>
    change (lettersCode t).length+1≤code (.cons i a t)
    have ht := code_tail_lt i a t
    omega

/-- Scan the actual nested Buchholz term, retaining its top-level
principal letters as a reversed packed word. -/
def collectLettersStep (s : Nat) : Nat :=
  let t := (Aperture.Batch.decode s).1
  let w := (Aperture.Batch.decode s).2
  if t=0 then s else
    let p := Aperture.Batch.decode (t-1)
    let q := Aperture.Batch.decode p.2
    encode q.2 (encode (encode p.1 q.1) w+1)

def collectLettersStepPR : PR 1 :=
  let s : PR 1 := .proj 0
  let t := one first s
  let w := one second s
  let p := one pred t
  let q := one second p
  chooseZero t s (pair (one second q)
    (inc (pair (pair (one first p) (one first q)) w)))

theorem collectLettersStepExact (s : Nat) :
    unary collectLettersStepPR s=collectLettersStep s := by
  unfold unary collectLettersStepPR collectLettersStep
  simp only [runChoose,runOne,runFirst,runSecond,runPair,runInc,runPred]
  rfl

theorem collectLettersLoop (t : Term) (w : List Nat) (fuel : Nat)
    (h : (lettersCode t).length≤fuel) :
    loop collectLettersStep fuel (encode (code t) (pack w)) =
      encode 0 (pack ((lettersCode t).reverse++w)) := by
  induction t generalizing w fuel with
  | zero =>
    change loop collectLettersStep fuel (encode 0 (pack w))=encode 0 (pack w)
    exact frozen (show collectLettersStep (encode 0 (pack w))=encode 0 (pack w) by
      simp [collectLettersStep,decoded]) fuel
  | cons i a t _ ih =>
    cases fuel with
    | zero => simp [lettersCode,letters] at h
    | succ n =>
      have he : collectLettersStep (encode (code (.cons i a t)) (pack w)) =
          encode (code t) (pack (principalCode (i,a)::w)) := by
        simp [collectLettersStep,code,decoded,pack,principalCode]
      rw [loopStep,he,ih _ n (by simpa [lettersCode,letters] using h)]
      simp [lettersCode,letters,List.reverse_cons,List.append_assoc]

def collectLettersPR : PR 1 :=
  let t : PR 1 := .proj 0
  one second (two (iterate collectLettersStepPR) t (pair t .zero))

def lettersPR : PR 1 := two PackedWords.reverseAppendPR (one collectLettersPR (.proj 0)) .zero

theorem collectLettersExact (t : Term) :
    unary collectLettersPR (code t)=pack (lettersCode t).reverse := by
  unfold collectLettersPR unary
  simp only [runOne,runTwo,runSecond,runPair]
  change (Aperture.Batch.decode (test (iterate collectLettersStepPR) (code t)
    (encode (code t) 0))).2=_
  rw [runIterate,show unary collectLettersStepPR=collectLettersStep from funext collectLettersStepExact,
    show (0:Nat)=pack [] from rfl,collectLettersLoop t [] _ (lettersLength t),decoded]
  simp

theorem lettersExact (t : Term) :
    unary lettersPR (code t)=pack (lettersCode t) := by
  unfold lettersPR unary
  simp only [runTwo,runOne]
  change test PackedWords.reverseAppendPR (unary collectLettersPR (code t)) 0=_
  rw [collectLettersExact,show (0:Nat)=pack [] from rfl,PackedWords.reverseAppendExact]
  simp

#print axioms lettersExact

end ParameterFreeReaders.Buchholz

namespace ParameterFreeReaders.Buchholz
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code

def buildTermStep (s : Nat) : Nat :=
  let w := (Aperture.Batch.decode s).1
  let t := (Aperture.Batch.decode s).2
  if w=0 then s else
    let r := Aperture.Batch.decode (w-1)
    let p := Aperture.Batch.decode r.1
    encode r.2 (encode p.1 (encode p.2 t)+1)

def buildTermStepPR : PR 1 :=
  let s : PR 1 := .proj 0
  let w := one first s
  let t := one second s
  let r := one pred w
  let p := one first r
  chooseZero w s (pair (one second r)
    (inc (pair (one first p) (pair (one second p) t))))

theorem buildTermStepExact (s : Nat) :
    unary buildTermStepPR s=buildTermStep s := by
  unfold unary buildTermStepPR buildTermStep
  simp only [runChoose,runOne,runFirst,runSecond,runPair,runInc,runPred]
  rfl

theorem buildTermLoop (w u : List Principal) (fuel : Nat) (h : w.length≤fuel) :
    loop buildTermStep fuel (encode (pack (w.map principalCode)) (code (wordTerm u))) =
      encode 0 (code (wordTerm (w.reverse++u))) := by
  induction w generalizing u fuel with
  | nil =>
    simp only [List.map_nil,pack,List.reverse_nil,List.nil_append]
    exact frozen (show buildTermStep (encode 0 (code (wordTerm u)))=
      encode 0 (code (wordTerm u)) by simp [buildTermStep,decoded]) fuel
  | cons p w ih =>
    obtain ⟨i,a⟩ := p
    cases fuel with
    | zero => simp at h
    | succ n =>
      have he : buildTermStep (encode (pack (((i,a)::w).map principalCode)) (code (wordTerm u))) =
          encode (pack (w.map principalCode)) (code (wordTerm ((i,a)::u))) := by
        simp [buildTermStep,code,decoded,pack,principalCode,wordTerm]
      rw [loopStep,he,ih ((i,a)::u) n (by simpa using h)]
      simp [List.reverse_cons,List.append_assoc]

def buildTermPR : PR 1 :=
  let w : PR 1 := .proj 0
  one second (two (iterate buildTermStepPR) w (pair w .zero))

def wordTermPR : PR 1 := one buildTermPR (two PackedWords.reverseAppendPR (.proj 0) .zero)

theorem buildTermExact (w : List Principal) :
    unary buildTermPR (pack (w.map principalCode))=code (wordTerm w.reverse) := by
  unfold unary buildTermPR
  simp only [runOne,runTwo,runSecond,runPair]
  change (Aperture.Batch.decode (test (iterate buildTermStepPR)
    (pack (w.map principalCode)) (encode (pack (w.map principalCode)) 0))).2=_
  rw [runIterate,show unary buildTermStepPR=buildTermStep from funext buildTermStepExact,
    show (0:Nat)=code (wordTerm []) from rfl,buildTermLoop w [] _ (by
      simpa using Numeric.packedLength (w.map principalCode)),decoded]
  simp

theorem wordTermExact (w : List Principal) :
    unary wordTermPR (pack (w.map principalCode))=code (wordTerm w) := by
  unfold wordTermPR unary
  simp only [runOne,runTwo]
  change unary buildTermPR (test PackedWords.reverseAppendPR (pack (w.map principalCode)) 0)=_
  rw [show (0:Nat)=pack [] from rfl,PackedWords.reverseAppendExact,List.append_nil,
    ← List.map_reverse,buildTermExact,List.reverse_reverse]

theorem wordTermLettersPR (t : Nat) :
    unary wordTermPR (unary lettersPR t)=t := by
  rw [← code_uncode t,lettersExact,lettersCode,wordTermExact,wordTermLetters]

#print axioms wordTermLettersPR

end ParameterFreeReaders.Buchholz

namespace ParameterFreeReaders.Buchholz
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code

def principalDecode (n : Nat) : Principal :=
  ((Aperture.Batch.decode n).1,uncode (Aperture.Batch.decode n).2)

theorem codePrincipalDecode (n : Nat) : principalCode (principalDecode n)=n := by
  simp [principalDecode,principalCode,code_uncode,encoded]

theorem decodePrincipalCode (p : Principal) : principalDecode (principalCode p)=p := by
  obtain ⟨i,a⟩ := p
  simp [principalDecode,principalCode,decoded,uncode_code]

theorem lettersWordTermPR (n : Nat) :
    unary lettersPR (unary wordTermPR n)=n := by
  let w := (unpack n).map principalDecode
  have he : w.map principalCode=unpack n := by
    simp [w,List.map_map,Function.comp_def,codePrincipalDecode]
  have hp : pack (w.map principalCode)=n := by rw [he,pack_unpack]
  rw [← hp,wordTermExact,lettersExact,lettersCode,lettersWordTerm]

#print axioms lettersWordTermPR

/-- Actual native concatenation and repeated letters, defined by
the checked primitive-recursive word isomorphism. -/
def termAppendPR : PR 2 := one wordTermPR
  (two PackedWords.appendPR (one lettersPR (.proj 0)) (one lettersPR (.proj 1)))

def termRepeatPR : PR 2 := one wordTermPR (two PackedWords.repeatPR (.proj 0) (.proj 1))

theorem termAppendExact (t u : Term) :
    test termAppendPR (code t) (code u)=code (wordTerm (letters t++letters u)) := by
  unfold termAppendPR test
  simp only [runOne,runTwo]
  change unary wordTermPR (test PackedWords.appendPR (unary lettersPR (code t))
    (unary lettersPR (code u)))=_
  rw [lettersExact,lettersExact,PackedWords.appendExact,lettersCode,lettersCode,
    ← List.map_append,wordTermExact]

theorem termRepeatExact (n : Nat) (p : Principal) :
    test termRepeatPR n (principalCode p)=code (wordTerm (List.replicate n p)) := by
  unfold termRepeatPR test
  simp only [runOne,runTwo]
  change unary wordTermPR (test PackedWords.repeatPR n (principalCode p))=_
  rw [PackedWords.repeatExact,← List.map_replicate,wordTermExact]

#print axioms termAppendExact
#print axioms termRepeatExact

end ParameterFreeReaders.Buchholz

namespace ParameterFreeReaders.Buchholz
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code

def singletonPR : PR 1 :=
  inc (pair (one first (.proj 0)) (pair (one second (.proj 0)) .zero))

theorem singletonExact (p : Principal) :
    unary singletonPR (principalCode p)=code (D p.1 p.2) := by
  unfold singletonPR unary
  simp only [runInc,runPair,runOne,runFirst,runSecond]
  change encode (Aperture.Batch.decode (principalCode p)).1 (encode (Aperture.Batch.decode (principalCode p)).2 0)+1=encode p.1 (encode (code p.2) 0)+1
  simp [principalCode,decoded]

def principalComparePR : PR 2 :=
  two comparePR (one singletonPR (.proj 0)) (one singletonPR (.proj 1))

theorem principalCompareExact (p q : Principal) :
    test principalComparePR (principalCode p) (principalCode q)=1 ↔ PBefore p q := by
  unfold principalComparePR test
  simp only [runTwo,runOne]
  change test comparePR (unary singletonPR (principalCode p)) (unary singletonPR (principalCode q))=1 ↔ _
  rw [singletonExact,singletonExact,comparePRTerm]
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := q
  constructor
  · intro h
    cases h with
    | index h => exact Or.inl h
    | arg h => exact Or.inr ⟨rfl,h⟩
    | tail h => cases h
  · intro h
    rcases h with h|⟨he,h⟩
    · exact .index h
    · change i=j at he
      subst j
      exact .arg h

def termSplitPR : PR 2 :=
  let s := two PackedWords.splitPR (.proj 0) (one lettersPR (.proj 1))
  pair (one first s) (one wordTermPR (one second s))

theorem termSplitExact (p : Principal) (t : Term) :
    test termSplitPR (principalCode p) (code t)=
      encode (((lettersCode t).takeWhile (· == principalCode p)).length)
        (unary wordTermPR (pack ((lettersCode t).dropWhile (· == principalCode p)))) := by
  unfold termSplitPR test
  simp only [runTwo,runOne,runPair,runFirst,runSecond]
  change encode (Aperture.Batch.decode (test PackedWords.splitPR (principalCode p)
    (unary lettersPR (code t)))).1 (unary wordTermPR (Aperture.Batch.decode
    (test PackedWords.splitPR (principalCode p) (unary lettersPR (code t)))).2)=_
  rw [lettersExact,PackedWords.splitExact,decoded]

def termLengthPR : PR 1 := one PackedWords.lengthPR (one lettersPR (.proj 0))

theorem termLengthExact (t : Term) : unary termLengthPR (code t)=(letters t).length := by
  unfold termLengthPR unary
  simp only [runOne]
  change unary PackedWords.lengthPR (unary lettersPR (code t))=_
  rw [lettersExact,PackedWords.lengthExact]
  simp [lettersCode]

#print axioms principalCompareExact
#print axioms termSplitExact
#print axioms termLengthExact

end ParameterFreeReaders.Buchholz
