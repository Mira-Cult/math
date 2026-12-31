import PrimitiveDescent.Internal.PRDescentGenerate

/-! external truth of the actual raw controlled
driver termination sentence, for every seed including malformed seed
numbers. This does not assert the internal derivability threshold. -/
namespace GradedClockReflection.Driver
open Aperture.Bridge Aperture.Batch Aperture.KB
open Aperture.Code
open Aperture.Graded.PrimitiveDescent.Encoded
open Aperture.Graded
noncomputable section

def accumulator (b n : Nat) := loop (unary next) n (unary init b)
def rawReverse (s : Nat) := (decode (decode s).2).2

theorem reverseEq (b n : Nat) :
    test reverseDigits n b = rawReverse (accumulator b n) := by
  unfold test reverseDigits rawReverse accumulator
  rw [runOne,runSecond,runOne,runSecond,runTwo,runOne]
  exact congrArg (fun s => (decode (decode s).2).2) (runIterate next n (unary init b))

/-- The next numerical instruction always appends one digit, even
when no legal or typed private move is available. -/
theorem nextWord (s : Nat) :
    ∃ d, unpack (rawReverse (unary next s)) = d :: unpack (rawReverse s) := by
  unfold rawReverse next
  rw [pairEq,decoded,pairEq,decoded,consEq,unpack,decoded]
  simp only [rightEq,varEq]
  exact ⟨_,rfl⟩

theorem initialWord (b : Nat) : rawReverse (unary init b) = 0 := by
  unfold rawReverse init
  rw [pairEq,decoded,pairEq,decoded]
  simp [constEq]

def reversedWord (b n : Nat) := unpack (test reverseDigits n b)
def forwardWord (b n : Nat) := unpack (test bareDigits n b)

theorem reversedExtend (b n : Nat) :
    ∃ d, reversedWord b (n+1) = d :: reversedWord b n := by
  unfold reversedWord
  rw [reverseEq,reverseEq]
  exact nextWord (accumulator b n)

theorem reversedLength (b n : Nat) : (reversedWord b n).length = n := by
  induction n with
  | zero => simp [reversedWord,reverseEq,accumulator,loop,initialWord,unpack]
  | succ n ih =>
    obtain ⟨d,hd⟩ := reversedExtend b n
    simp [hd,ih]

theorem bareWordEq (b n : Nat) :
    test bareDigits n b = pack (reversedWord b n).reverse := by
  unfold bareDigits test
  rw [runTwo]
  change test (revMap (.proj 0)) n (test reverseDigits n b) = _
  have h := runRevMap (.proj 0) (reversedWord b n)
  rw [reversedLength] at h
  have e : unary (.proj 0) = id := rfl
  rw [e,List.map_id] at h
  simpa only [reversedWord,pack_unpack] using h

theorem forwardEq (b n : Nat) : forwardWord b n = (reversedWord b n).reverse := by
  unfold forwardWord
  rw [bareWordEq,unpack_pack]

theorem extendsWord (b n : Nat) :
    ∃ d, forwardWord b (n+1) = forwardWord b n ++ [d] := by
  obtain ⟨d,he⟩ := reversedExtend b n
  refine ⟨d,?_⟩
  simp [forwardEq,he]

def fixedAddress (b n : Nat) := test Aperture.Graded.PrimitiveDescent.Encoded.fixed n b + 1

theorem addressWord (b n : Nat) :
    unpack (fixedAddress b n) = (decode b).1 :: forwardWord b n := by
  unfold fixedAddress Aperture.Graded.PrimitiveDescent.Encoded.fixed test
  rw [runPair,runOne,runFirst,unpack,decoded]
  rfl

def passes (g b n : Nat) := unary (Wide.legalCode g) (fixedAddress b n) = 1

theorem passesIff (g b n : Nat) :
    passes g b n ↔ valid (Wide.board g) (unpack (fixedAddress b n)) = true := by
  unfold passes
  rw [Wide.legalCodeExact]
  cases valid (Wide.board g) (unpack (fixedAddress b n)) <;> decide

theorem descending (g b n : Nat) (h : passes g b n) (h' : passes g b (n+1)) :
    (Wide.historyOrder g).lt (fixedAddress b (n+1)) (fixedAddress b n) := by
  have v := (passesIff _ _ _).mp h
  have v' := (passesIff _ _ _).mp h'
  obtain ⟨d,hd⟩ := extendsWord b n
  have e : unpack (fixedAddress b (n+1)) =
      unpack (fixedAddress b n) ++ [d] := by
    simp [addressWord,hd]
  change earlier (Wide.board g) _ _ = true
  rw [earlier,v',v,e]
  simp [earlierExtension]

/-- The exact fixed raw driver cannot keep passing the public
width-choice legality test forever. No syntax/accepted proof premise
is used, and the grade need not even agree with the seed. -/
theorem terminates (g b : Nat) : ∃ n, ¬passes g b n := by
  apply Classical.byContradiction
  intro h
  let E := Wide.historyOrder g
  have bad (x : Nat) : ∀ n, fixedAddress b n = x → False := by
    induction x using E.wf.induction with
    | h x ih =>
      intro n e
      have all (j : Nat) : passes g b j :=
        Classical.byContradiction (fun no => h ⟨j,no⟩)
      have he := descending g b n (all n) (all (n+1))
      rw [e] at he
      exact ih _ he _ rfl
  exact bad (fixedAddress b 0) 0 rfl

def seedGrade (b : Nat) := (decode (decode b).2).1

theorem gradeTruth (g : Nat) :
    ∀ b, ∃ n, seedGrade b ≠ g ∨ ¬passes g b n :=
  fun b => ⟨(terminates g b).choose,.inr (terminates g b).choose_spec⟩

theorem unionTruth : ∀ b, ∃ n, ¬passes (seedGrade b) b n :=
  fun b => terminates (seedGrade b) b

#print axioms nextWord
#print axioms extendsWord
#print axioms gradeTruth
#print axioms unionTruth
end
end GradedClockReflection.Driver
