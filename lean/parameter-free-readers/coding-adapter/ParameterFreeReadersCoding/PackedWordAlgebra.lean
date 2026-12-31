import ParameterFreeReadersCoding.WordCompare
import ParameterFreeReadersCoding.BuchholzGenerators
import ParameterFreeReaders.DecreasingWords

namespace ParameterFreeReaders.PackedWords
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code

/-- Uniform bounded scan which reverses a packed word onto a second
word. A zero remaining word freezes the scan. -/
def reverseAppendStep (s : Nat) : Nat :=
  let a := (Aperture.Batch.decode s).1
  let b := (Aperture.Batch.decode s).2
  if a=0 then s else
    encode (Aperture.Batch.decode (a-1)).2 (encode (Aperture.Batch.decode (a-1)).1 b+1)

def reverseAppendStepPR : PR 1 :=
  let s : PR 1 := .proj 0
  let a := one first s
  let b := one second s
  chooseZero a s (pair (tl a) (inc (pair (hd a) b)))

theorem reverseAppendStepExact (s : Nat) : unary reverseAppendStepPR s=reverseAppendStep s := by
  unfold unary reverseAppendStepPR reverseAppendStep
  simp only [runChoose,runOne,runFirst,runSecond,runPair,runInc,runHd,runTl]
  rfl

theorem reverseAppendFrozen (b : Nat) : reverseAppendStep (encode 0 b)=encode 0 b := by
  simp [reverseAppendStep,decoded]

theorem reverseAppendLoop (xs ys : List Nat) (n : Nat) (hn : xs.length≤n) :
    loop reverseAppendStep n (encode (pack xs) (pack ys))=encode 0 (pack (xs.reverse++ys)) := by
  induction xs generalizing ys n with
  | nil =>
    simp only [pack,List.reverse_nil,List.nil_append]
    exact frozen (reverseAppendFrozen _) n
  | cons a xs ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [loopStep]
      have he : reverseAppendStep (encode (pack (a::xs)) (pack ys))=
          encode (pack xs) (pack (a::ys)) := by
        simp [reverseAppendStep,pack,decoded]
      rw [he,ih (a::ys) n (by simpa using hn)]
      simp [List.reverse_cons,List.append_assoc]

def reverseAppendPR : PR 2 :=
  let x : PR 2 := .proj 0
  let y : PR 2 := .proj 1
  one second (two (iterate reverseAppendStepPR) x (pair x y))

theorem reverseAppendExact (xs ys : List Nat) :
    test reverseAppendPR (pack xs) (pack ys)=pack (xs.reverse++ys) := by
  unfold test reverseAppendPR
  simp only [runOne,runSecond,runTwo,runPair]
  change (Aperture.Batch.decode (test (iterate reverseAppendStepPR)
    (pack xs) (encode (pack xs) (pack ys)))).2=_
  rw [runIterate,show unary reverseAppendStepPR=reverseAppendStep from funext reverseAppendStepExact,
    reverseAppendLoop xs ys _ (Numeric.packedLength xs),decoded]

def appendPR : PR 2 := two reverseAppendPR (two reverseAppendPR (.proj 0) .zero) (.proj 1)

theorem appendExact (xs ys : List Nat) :
    test appendPR (pack xs) (pack ys)=pack (xs++ys) := by
  unfold test appendPR
  simp only [runTwo]
  change test reverseAppendPR (test reverseAppendPR (pack xs) 0) (pack ys)=_
  rw [show (0:Nat)=pack [] from rfl,reverseAppendExact,reverseAppendExact]
  simp

def repeatPR : PR 2 := .recN .zero (inc (pair (.proj 2) (.proj 0)))

theorem repeatExact (n a : Nat) : test repeatPR n a=pack (List.replicate n a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (inc (pair (.proj 2) (.proj 0)) : PR 3).eval
      (cons (test repeatPR n a) (cons n (cons a Fin.elim0)))=_
    simp only [runInc,runPair]
    change encode a (test repeatPR n a)+1=_
    rw [ih]
    rfl

def lengthStep (s : Nat) : Nat :=
  let w := (Aperture.Batch.decode s).1
  let n := (Aperture.Batch.decode s).2
  if w=0 then s else encode (Aperture.Batch.decode (w-1)).2 (n+1)

def lengthStepPR : PR 1 :=
  let s : PR 1 := .proj 0
  let w := one first s
  let n := one second s
  chooseZero w s (pair (tl w) (inc n))

theorem lengthStepExact (s : Nat) : unary lengthStepPR s=lengthStep s := by
  unfold unary lengthStepPR lengthStep
  simp only [runChoose,runOne,runFirst,runSecond,runPair,runTl,runInc]
  rfl

theorem lengthLoop (xs : List Nat) (a fuel : Nat) (h : xs.length≤fuel) :
    loop lengthStep fuel (encode (pack xs) a)=encode 0 (a+xs.length) := by
  induction xs generalizing a fuel with
  | nil =>
    simp only [pack,List.length_nil,Nat.add_zero]
    exact frozen (show lengthStep (encode 0 a)=encode 0 a by simp [lengthStep,decoded]) fuel
  | cons x xs ih =>
    cases fuel with
    | zero => simp at h
    | succ fuel =>
      rw [loopStep]
      have he : lengthStep (encode (pack (x::xs)) a)=encode (pack xs) (a+1) := by
        simp [lengthStep,pack,decoded]
      rw [he,ih (a+1) fuel (by simpa using h)]
      congr 1
      simp
      omega

def lengthPR : PR 1 := one second (two (iterate lengthStepPR) (.proj 0) (pair (.proj 0) .zero))

theorem lengthExact (xs : List Nat) : unary lengthPR (pack xs)=xs.length := by
  unfold unary lengthPR
  simp only [runOne,runSecond,runTwo,runPair]
  change (Aperture.Batch.decode (test (iterate lengthStepPR) (pack xs)
    (encode (pack xs) 0))).2=_
  rw [runIterate,show unary lengthStepPR=lengthStep from funext lengthStepExact,
    lengthLoop xs 0 _ (Numeric.packedLength xs),decoded]
  simp

/-- Split a word into its leading run of a fixed symbol and its
remaining suffix. This is a bounded arithmetic operation; its
length uses no ordinal information. -/
def splitStep (a s : Nat) : Nat :=
  let n := (Aperture.Batch.decode s).1
  let w := (Aperture.Batch.decode s).2
  if w=0 then s
  else if (Aperture.Batch.decode (w-1)).1=a then encode (n+1) (Aperture.Batch.decode (w-1)).2
  else s

def splitStepPR : PR 2 :=
  let a : PR 2 := .proj 0
  let s : PR 2 := .proj 1
  let n := one first s
  let w := one second s
  chooseZero w s (eqIf (hd w) a (pair (inc n) (tl w)) s)

theorem splitStepExact (a s : Nat) : test splitStepPR a s=splitStep a s := by
  unfold splitStepPR splitStep test
  simp only [runChoose,runEq,runOne,runFirst,runSecond,runPair,runInc,runHd,runTl]
  rfl

def splitPR : PR 2 :=
  let a : PR 2 := .proj 0
  let w : PR 2 := .proj 1
  let loopPR : PR 3 := .recN (.proj 0) (two splitStepPR (.proj 3) (.proj 0))
  Buchholz.three loopPR w (pair .zero w) a

theorem splitRec (a n s : Nat) :
    Buchholz.eval3 (.recN (.proj 0) (two splitStepPR (.proj 3) (.proj 0))) n s a =
      loop (splitStep a) n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (two splitStepPR (.proj 3) (.proj 0) : PR 4).eval
      (cons (Buchholz.eval3 (.recN (.proj 0) (two splitStepPR (.proj 3) (.proj 0))) n s a)
        (cons n (cons s (cons a Fin.elim0))))=_
    rw [runTwo]
    change test splitStepPR a (Buchholz.eval3 (.recN (.proj 0) (two splitStepPR (.proj 3) (.proj 0))) n s a)=_
    rw [ih,splitStepExact]
    rfl

theorem splitLoop (a : Nat) (xs : List Nat) (k fuel : Nat) (h : xs.length≤fuel) :
    loop (splitStep a) fuel (encode k (pack xs)) =
      encode (k+(xs.takeWhile (· == a)).length) (pack (xs.dropWhile (· == a))) := by
  induction xs generalizing k fuel with
  | nil =>
    simp only [pack,List.takeWhile_nil,List.dropWhile_nil,List.length_nil,Nat.add_zero]
    exact frozen (show splitStep a (encode k 0)=encode k 0 by simp [splitStep,decoded]) fuel
  | cons x xs ih =>
    by_cases e : x=a
    · subst x
      cases fuel with
      | zero => simp at h
      | succ fuel =>
        rw [loopStep]
        have he : splitStep a (encode k (pack (a::xs)))=encode (k+1) (pack xs) := by
          simp [splitStep,pack,decoded]
        rw [he,ih (k+1) fuel (by simpa using h)]
        simp [List.takeWhile,List.dropWhile,Nat.add_assoc]
        congr 1
        omega
    · have he : splitStep a (encode k (pack (x::xs)))=encode k (pack (x::xs)) := by
        simp [splitStep,pack,decoded,e]
      rw [frozen he]
      have hbeq : (x==a)=false := by simp [e]
      simp [List.takeWhile,List.dropWhile,hbeq]

theorem splitExact (a : Nat) (xs : List Nat) :
    test splitPR a (pack xs)=encode ((xs.takeWhile (· == a)).length) (pack (xs.dropWhile (· == a))) := by
  unfold test splitPR
  simp only [Buchholz.runThree,runPair]
  change Buchholz.eval3 (.recN (.proj 0) (two splitStepPR (.proj 3) (.proj 0)))
      (pack xs) (encode 0 (pack xs)) a=_
  rw [splitRec,splitLoop a xs 0 _ (Numeric.packedLength xs)]
  simp

#print axioms appendExact
#print axioms repeatExact
#print axioms lengthExact
#print axioms splitExact

end ParameterFreeReaders.PackedWords
