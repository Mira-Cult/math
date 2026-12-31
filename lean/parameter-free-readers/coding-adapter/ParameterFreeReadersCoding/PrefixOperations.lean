import ParameterFreeReadersCoding.WordDecomposition

namespace ParameterFreeReaders.Buchholz
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code

def appendOnePR : PR 2 := two termAppendPR (.proj 0) (one singletonPR (.proj 1))

theorem appendOneExact (t : Term) (p : Principal) :
    test appendOnePR (code t) (principalCode p)=code (wordTerm (letters t++[p])) := by
  unfold appendOnePR test
  simp only [runTwo,runOne]
  change test termAppendPR (code t) (unary singletonPR (principalCode p))=_
  rw [singletonExact,termAppendExact]
  obtain ⟨i,a⟩ := p
  rfl

def prefixExtensionPR : PR 3 := two termAppendPR (.proj 0)
  (two termAppendPR (one singletonPR (.proj 1)) (.proj 2))

theorem prefixExtensionExact (u : Term) (p : Principal) (v : Term) :
    eval3 prefixExtensionPR (code u) (principalCode p) (code v)=
      code (wordTerm (letters u++p::letters v)) := by
  unfold prefixExtensionPR eval3
  simp only [runTwo,runOne]
  change test termAppendPR (code u)
    (test termAppendPR (unary singletonPR (principalCode p)) (code v))=_
  rw [singletonExact,termAppendExact,termAppendExact,lettersWordTerm]
  obtain ⟨i,a⟩ := p
  rfl

end ParameterFreeReaders.Buchholz

namespace ParameterFreeReaders.Buchholz
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code

/-- Does z extend u by a (possibly empty) suffix with head at most a?
On a legal word, this bounds all suffix principals. The check uses
literal drop, native concatenation and principal comparison. -/
def extLEPR : PR 3 :=
  let a : PR 3 := .proj 0
  let u : PR 3 := .proj 1
  let z : PR 3 := .proj 2
  let v := two termDropPR (one termLengthPR u) z
  let b := one principalHeadPR v
  let yes := inc (.zero : PR 3)
  eqIf (two termAppendPR u v) z
    (chooseZero v yes (eqIf b a yes (two principalComparePR b a))) .zero

theorem extLEOfPrefix (u : Term) (b : Principal) (v : Term) :
    eval3 extLEPR (principalCode b) (code u)
      (code (wordTerm (letters u++b::letters v)))=1 := by
  unfold extLEPR eval3
  simp only [runEq,runTwo,runOne,runChoose,runInc]
  let z := code (wordTerm (letters u++b::letters v))
  change (if test termAppendPR (code u)
      (test termDropPR (unary termLengthPR (code u)) z)=z then
    if test termDropPR (unary termLengthPR (code u)) z=0 then 1
    else if unary principalHeadPR (test termDropPR (unary termLengthPR (code u)) z)
      =principalCode b then 1 else test principalComparePR
        (unary principalHeadPR (test termDropPR (unary termLengthPR (code u)) z)) (principalCode b)
    else 0)=1
  have hv : test termDropPR (unary termLengthPR (code u)) z=code (wordTerm (b::letters v)) := by
    unfold z
    rw [termLengthExact,termDropExact,lettersWordTerm,List.drop_append_length]
  rw [hv,termAppendExact,lettersWordTerm]
  have he : code (wordTerm (letters u++b::letters v))=z := rfl
  rw [ite_eq_left he]
  by_cases hz : code (wordTerm (b::letters v))=0
  · simp [hz]
  · rw [ite_eq_right hz,principalHeadExact]
    simp

/-- Arithmetic prefix-extension graph implies the exact bound
predicate for its first appended principal. -/
theorem extLEOfGraph (u b v z : Nat) (h : eval3 prefixExtensionPR u b v=z) :
    eval3 extLEPR b u z=1 := by
  rw [← h]
  rw [← codePrincipalDecode b,← code_uncode u,← code_uncode v,prefixExtensionExact]
  exact extLEOfPrefix _ _ _

#print axioms extLEOfGraph

end ParameterFreeReaders.Buchholz

namespace ParameterFreeReaders.Buchholz
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code

def repeatPrefixPR : PR 3 := two termAppendPR (.proj 0)
  (two termRepeatPR (.proj 2) (.proj 1))

theorem repeatPrefixExact (u : Term) (a : Principal) (n : Nat) :
    eval3 repeatPrefixPR (code u) (principalCode a) n =
      code (wordTerm (letters u++List.replicate n a)) := by
  unfold repeatPrefixPR eval3
  simp only [runTwo]
  change test termAppendPR (code u) (test termRepeatPR n (principalCode a))=_
  rw [termRepeatExact,termAppendExact,lettersWordTerm]

theorem repeatPrefixZero (u a : Nat) : eval3 repeatPrefixPR u a 0=u := by
  rw [← code_uncode u,← codePrincipalDecode a,repeatPrefixExact]
  simp [wordTermLetters,code_uncode]

theorem repeatPrefixStep (u a n : Nat) :
    test appendOnePR (eval3 repeatPrefixPR u a n) a=eval3 repeatPrefixPR u a (n+1) := by
  rw [← code_uncode u,← codePrincipalDecode a,repeatPrefixExact,repeatPrefixExact,appendOneExact,lettersWordTerm]
  simp [List.replicate_succ',List.append_assoc]

def repeatPrefixWitnessPR : PR 2 :=
  Buchholz.three repeatPrefixPR (.proj 0) (one first (.proj 1)) (one second (.proj 1))

theorem repeatPrefixWitnessExact (u a n : Nat) :
    test repeatPrefixWitnessPR u (encode a n)=eval3 repeatPrefixPR u a n := by
  unfold repeatPrefixWitnessPR test
  simp only [runThree,runOne,runFirst,runSecond]
  change eval3 repeatPrefixPR u (Aperture.Batch.decode (encode a n)).1 (Aperture.Batch.decode (encode a n)).2=_
  rw [decoded]

#print axioms repeatPrefixStep

end ParameterFreeReaders.Buchholz
