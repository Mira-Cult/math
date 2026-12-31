import ParameterFreeReadersCoding.BuchholzWordCode
import ParameterFreeReaders.WordInductionSchema

namespace ParameterFreeReaders.PackedWords
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code

def dropStepPR : PR 1 := chooseZero (.proj 0) .zero (tl (.proj 0))
def dropPR : PR 2 := two (iterate dropStepPR) (.proj 0) (.proj 1)

theorem dropStepExact (w : List Nat) :
    unary dropStepPR (pack w)=pack w.tail := by
  cases w with
  | nil => rfl
  | cons x xs =>
    unfold dropStepPR unary
    simp only [runChoose,runTl]
    change (if pack (x::xs)=0 then 0 else
      (Aperture.Batch.decode (pack (x::xs)-1)).2)=pack xs
    simp [pack,decoded]

theorem dropLoop (w : List Nat) (n : Nat) :
    loop (unary dropStepPR) n (pack w)=pack (w.drop n) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [loopStep,dropStepExact,ih]
    cases w <;> simp

theorem dropExact (n : Nat) (w : List Nat) :
    test dropPR n (pack w)=pack (w.drop n) := by
  unfold dropPR test
  rw [runTwo]
  change test (iterate dropStepPR) n (pack w)=_
  rw [runIterate,dropLoop]

#print axioms dropExact

end ParameterFreeReaders.PackedWords

namespace ParameterFreeReaders.Buchholz
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code

def termDropPR : PR 2 := one wordTermPR (two PackedWords.dropPR (.proj 0) (one lettersPR (.proj 1)))

theorem termDropExact (n : Nat) (t : Term) :
    test termDropPR n (code t)=code (wordTerm ((letters t).drop n)) := by
  unfold termDropPR test
  simp only [runOne,runTwo]
  change unary wordTermPR (test PackedWords.dropPR n (unary lettersPR (code t)))=_
  rw [lettersExact,PackedWords.dropExact,lettersCode,← List.map_drop,wordTermExact]

def principalHeadPR : PR 1 := hd (one lettersPR (.proj 0))

theorem principalHeadExact (p : Principal) (w : List Principal) :
    unary principalHeadPR (code (wordTerm (p::w)))=principalCode p := by
  unfold principalHeadPR unary
  simp only [runHd,runOne]
  change (Aperture.Batch.decode (unary lettersPR (code (wordTerm (p::w)))-1)).1=_
  rw [lettersExact,lettersCode,lettersWordTerm]
  simp [pack,decoded]

theorem wordLexLT {u v : List Principal} (h : DecreasingWords.Lex PBefore u v) :
    LT (wordTerm u) (wordTerm v) := by
  induction h with
  | «prefix» => exact .zero
  | @head a b xs ys h =>
    obtain ⟨i,a⟩ := a
    obtain ⟨j,b⟩ := b
    rcases h with h|⟨he,h⟩
    · exact .index h
    · change i=j at he
      subst j
      exact .arg h
  | tail h ih => exact .tail ih

/-- The two finite witness outputs in the nontrivial prefix
decomposition case are computed from the actual codes. -/
def decomposeHeadPR : PR 2 := one principalHeadPR
  (two termDropPR (one termLengthPR (.proj 0)) (.proj 1))
def decomposeTailPR : PR 2 := two termDropPR
  (inc (one termLengthPR (.proj 0))) (.proj 1)

theorem decomposeHeadExact (u : Term) (p : Principal) (v : List Principal) :
    test decomposeHeadPR (code u) (code (wordTerm (letters u++p::v)))=principalCode p := by
  unfold decomposeHeadPR test
  simp only [runOne,runTwo]
  change unary principalHeadPR (test termDropPR (unary termLengthPR (code u))
    (code (wordTerm (letters u++p::v))))=_
  rw [termLengthExact,termDropExact,lettersWordTerm,List.drop_append_length,principalHeadExact]

theorem decomposeTailExact (u : Term) (p : Principal) (v : List Principal) :
    test decomposeTailPR (code u) (code (wordTerm (letters u++p::v)))=code (wordTerm v) := by
  unfold decomposeTailPR test
  simp only [runInc,runOne,runTwo]
  change test termDropPR (unary termLengthPR (code u)+1) (code (wordTerm (letters u++p::v)))=_
  rw [termLengthExact,termDropExact,lettersWordTerm,← List.drop_drop,List.drop_append_length]
  rfl

theorem decomposePrefix {z u : Term} {p : Principal}
    (h : LT z (wordTerm (letters u++[p]))) (hn : ¬LT z u) (hne : z≠u) :
    let b := principalDecode (test decomposeHeadPR (code u) (code z))
    let v := uncode (test decomposeTailPR (code u) (code z))
    PBefore b p ∧ z=wordTerm (letters u++b::letters v) := by
  have hl := ltLex h
  rw [lettersWordTerm] at hl
  rcases DecreasingWords.lexAppendSingleton PBefore hl with h'|h'|⟨b,v,h',hb⟩
  · exact False.elim (hn (by simpa [wordTermLetters] using wordLexLT h'))
  · exact False.elim (hne (by rw [← wordTermLetters z,← wordTermLetters u,h']))
  · have hz : z=wordTerm (letters u++b::v) := by
      rw [← wordTermLetters z,h']
    rw [hz,decomposeHeadExact,decomposeTailExact,decodePrincipalCode,uncode_code]
    dsimp only
    rw [lettersWordTerm]
    exact ⟨hb,rfl⟩

#print axioms decomposePrefix

end ParameterFreeReaders.Buchholz
