import ParameterFreeReadersCoding.SplitOperations

namespace ParameterFreeReaders.PackedWords
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code

def containsStep (a s : Nat) : Nat :=
  let f := (Aperture.Batch.decode s).1
  let w := (Aperture.Batch.decode s).2
  if f≠0 ∨ w=0 then s
  else if (Aperture.Batch.decode (w-1)).1=a then encode 1 ((Aperture.Batch.decode (w-1)).2)
  else encode 0 ((Aperture.Batch.decode (w-1)).2)

def containsStepPR : PR 2 :=
  let a : PR 2 := .proj 0
  let s : PR 2 := .proj 1
  let w := one second s
  let f := one first s
  chooseZero f (chooseZero w s
    (eqIf (hd w) a (pair (inc .zero) (tl w)) (pair .zero (tl w)))) s

theorem containsStepExact (a s : Nat) : test containsStepPR a s=containsStep a s := by
  unfold containsStepPR containsStep test
  simp only [runChoose,runEq,runOne,runFirst,runSecond,runPair,runInc,runHd,runTl]
  change (if (Aperture.Batch.decode s).1=0 then
    if (Aperture.Batch.decode s).2=0 then s
    else if (Aperture.Batch.decode ((Aperture.Batch.decode s).2-1)).1=a then _ else _
    else s)=_
  by_cases hf : (Aperture.Batch.decode s).1=0 <;>
    by_cases hw : (Aperture.Batch.decode s).2=0 <;> simp [hf,hw] <;> rfl

theorem containsLoop (a : Nat) (w : List Nat) (fuel : Nat) (hf : w.length≤fuel) :
    (Aperture.Batch.decode (loop (containsStep a) fuel (encode 0 (pack w)))).1=
      if a∈w then 1 else 0 := by
  induction w generalizing fuel with
  | nil =>
    have h : containsStep a (encode 0 0)=encode 0 0 := by simp [containsStep,decoded]
    rw [show pack ([] : List Nat)=0 from rfl,frozen h fuel,decoded]
    simp
  | cons b w ih =>
    cases fuel with
    | zero => simp at hf
    | succ n =>
      rw [loopStep]
      by_cases he : b=a
      · subst b
        have hs : containsStep a (encode 0 (pack (a::w)))=encode 1 (pack w) := by
          simp [containsStep,pack,decoded]
        have hz : containsStep a (encode 1 (pack w))=encode 1 (pack w) := by simp [containsStep,decoded]
        rw [hs,frozen hz n,decoded]
        simp
      · have hs : containsStep a (encode 0 (pack (b::w)))=encode 0 (pack w) := by
          simp [containsStep,pack,decoded,he]
        rw [hs,ih n (by simpa using hf)]
        simp [Ne.symm he]

def containsPR : PR 2 :=
  let a : PR 2 := .proj 0
  let w : PR 2 := .proj 1
  let loopPR : PR 3 := .recN (.proj 0) (two containsStepPR (.proj 3) (.proj 0))
  one first (Buchholz.three loopPR w (pair .zero w) a)

theorem containsRec (a n s : Nat) :
    Buchholz.eval3 (.recN (.proj 0) (two containsStepPR (.proj 3) (.proj 0))) n s a =
      loop (containsStep a) n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (two containsStepPR (.proj 3) (.proj 0) : PR 4).eval
      (cons (Buchholz.eval3 (.recN (.proj 0) (two containsStepPR (.proj 3) (.proj 0))) n s a)
        (cons n (cons s (cons a Fin.elim0))))=_
    rw [runTwo]
    change test containsStepPR a
      (Buchholz.eval3 (.recN (.proj 0) (two containsStepPR (.proj 3) (.proj 0))) n s a)=_
    rw [ih,containsStepExact]
    rfl

theorem containsExact (a : Nat) (w : List Nat) :
    test containsPR a (pack w)=if a∈w then 1 else 0 := by
  unfold containsPR test
  simp only [runOne,runFirst,Buchholz.runThree,runPair]
  change (Aperture.Batch.decode (Buchholz.eval3 (.recN (.proj 0) (two containsStepPR (.proj 3) (.proj 0)))
    (pack w) (encode 0 (pack w)) a)).1=_
  rw [containsRec,containsLoop _ _ _ (Numeric.packedLength w)]

end ParameterFreeReaders.PackedWords

namespace ParameterFreeReaders.Buchholz
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code

def principalMemberPR : PR 2 := two PackedWords.containsPR (.proj 0) (one lettersPR (.proj 1))

theorem principalMemberExact (p : Principal) (t : Term) :
    test principalMemberPR (principalCode p) (code t)=1 ↔ p∈letters t := by
  unfold principalMemberPR test
  simp only [runTwo,runOne]
  change test PackedWords.containsPR (principalCode p) (unary lettersPR (code t))=1 ↔ _
  rw [lettersExact,PackedWords.containsExact]
  have h : principalCode p∈lettersCode t ↔ p∈letters t := by
    unfold lettersCode
    constructor
    · intro hp
      obtain ⟨q,hq,he⟩ := List.mem_map.mp hp
      have he' : q=p := by rw [← decodePrincipalCode q,← decodePrincipalCode p,he]
      simpa [he'] using hq
    · exact List.mem_map_of_mem
  by_cases hc : principalCode p∈lettersCode t
  · simp [hc,h.mp hc]
  · simp [hc]
    exact fun hp => hc (h.mpr hp)

theorem prefixMember {u z : Term} (h : test prefixPR (code u) (code z)=1)
    {p : Principal} (hp : p∈letters u) : p∈letters z := by
  have he := (prefixPRExact u z).mp h
  rw [he,lettersWordTerm]
  exact List.mem_append_left _ hp

theorem prefixExtensionMember (u : Term) (b : Principal) (v z : Term)
    (h : eval3 prefixExtensionPR (code u) (principalCode b) (code v)=code z) :
    b∈letters z := by
  rw [prefixExtensionExact] at h
  rw [← code_injective h,lettersWordTerm]
  simp

theorem legalPrefixWords (u v : List Principal) (h : Legal (wordTerm (u++v))) :
    Legal (wordTerm u) := by
  induction u with
  | nil => trivial
  | cons p u ih =>
    obtain ⟨i,a⟩ := p
    refine ⟨h.1,ih h.2.1,h.2.2.1,?_⟩
    cases u with
    | nil => trivial
    | cons q u =>
      obtain ⟨j,b⟩ := q
      exact h.2.2.2

theorem prefixLegal {u z : Term} (h : test prefixPR (code u) (code z)=1)
    (hz : Legal z) : Legal u := by
  have he := (prefixPRExact u z).mp h
  rw [he] at hz
  simpa only [wordTermLetters] using legalPrefixWords _ _ hz

#print axioms principalMemberExact
#print axioms prefixMember
#print axioms prefixExtensionMember
#print axioms prefixLegal

end ParameterFreeReaders.Buchholz

namespace ParameterFreeReaders.Buchholz
open Aperture.Bridge Aperture.Code

theorem firstHeadWitness (z : Term) (hz : z≠.zero) :
    let a := unary principalHeadPR (code z)
    test principalMemberPR a (code z)=1 ∧ eval3 extLEPR a 0 (code z)=1 := by
  cases z with
  | zero => exact False.elim (hz rfl)
  | cons i a t =>
    have hh : wordTerm ((i,a)::letters t)=.cons i a t := by
      simp [wordTerm,wordTermLetters]
    have ha := principalHeadExact (i,a) (letters t)
    rw [hh] at ha
    dsimp only
    rw [ha]
    refine ⟨(principalMemberExact _ _).mpr (by simp [letters]),?_⟩
    have h := extLEOfPrefix .zero (i,a) t
    change eval3 extLEPR (principalCode (i,a)) 0 (code (wordTerm ((i,a)::letters t)))=1 at h
    rw [hh] at h
    exact h

#print axioms firstHeadWitness

end ParameterFreeReaders.Buchholz
