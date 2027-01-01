import PrimitiveDescent.Internal.PRDescentReviewNativeCore

/-! The total numerical accumulator always appends one digit, even
if run on an inactive state. Literal accepted extension through the
next stage therefore forces actual readiness. No host well-foundedness
or consistency theorem is used. -/
set_option autoImplicit false
namespace StockDriverReady
open Z3Source Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Graded
open Aperture.Graded.PrimitiveDescent
open Aperture.Code (unary loop runIterate iterate one two left right hd tl inc
  runRevMap revMap runOne runTwo runPair runInc)
open DescentReview

def reverseField (x : Nat) : Nat := (decode (decode x).2).2

theorem reverseDigitsRead (n s : Nat) :
    test Encoded.reverseDigits n s =
      reverseField (loop (unary Encoded.next) n (unary Encoded.init s)) := by
  unfold test Encoded.reverseDigits
  rw [runOne,Aperture.Code.runSecond,runOne,Aperture.Code.runSecond,runTwo,runOne]
  change reverseField (test (iterate Encoded.next) n (unary Encoded.init s)) = _
  rw [runIterate]

theorem nextReverseField (x : Nat) :
    ∃ a, reverseField (unary Encoded.next x) = encode a (reverseField x)+1 := by
  unfold reverseField
  simp only [Encoded.next,clock_code]
  exact ⟨_,rfl⟩

theorem reverseExtends {g d : Nat} (b : Raw.Body g d) (n : Nat)
    (h : Ready b start n) :
    ∃ a, test Encoded.reverseDigits (n+1) (Encoded.seed b) =
      pack (a::(word b start n).reverse) := by
  let u := loop (unary Encoded.next) n (unary Encoded.init (Encoded.seed b))
  obtain ⟨a,ha⟩ := nextReverseField u
  have prev := Encoded.reverseSpec b n h
  rw [reverseDigitsRead] at prev
  change reverseField u = _ at prev
  refine ⟨a,?_⟩
  rw [reverseDigitsRead,loop]
  change reverseField (unary Encoded.next u) = _
  rw [ha,prev]
  rfl

theorem bareExtends {g d : Nat} (b : Raw.Body g d) (n : Nat)
    (h : Ready b start n) :
    ∃ a, test Encoded.bareDigits (n+1) (Encoded.seed b) =
      pack (word b start n ++ [a]) := by
  obtain ⟨a,ha⟩ := reverseExtends b n h
  refine ⟨a,?_⟩
  unfold test Encoded.bareDigits
  rw [runTwo]
  change test (revMap (.proj 0)) (n+1)
    (test Encoded.reverseDigits (n+1) (Encoded.seed b)) = _
  rw [ha]
  have e := runRevMap (.proj 0) (a::(word b start n).reverse)
  have length : (a::(word b start n).reverse).length = n+1 := by
    rw [List.length_cons,List.length_reverse,Encoded.wordLength]
  rw [length,show unary (.proj 0) = id from rfl,List.map_id,List.reverse_cons,List.reverse_reverse] at e
  exact e

theorem allExtends {g d : Nat} (b : Raw.Body g d) (n : Nat)
    (h : Ready b start n) :
    ∃ a, test Encoded.allGrades (n+1) (Encoded.seed b) =
      Wide.seat g d (pack (word b start n ++ [a])) := by
  obtain ⟨a,ha⟩ := bareExtends b n h
  refine ⟨a,?_⟩
  unfold test Encoded.allGrades
  rw [runPair,runOne,Aperture.Code.runFirst,runOne,Aperture.Code.runSecond,runInc]
  change encode (decode (decode (Encoded.seed b)).2).1
    (test Encoded.fixed (n+1) (Encoded.seed b)+1) = _
  unfold test Encoded.fixed
  rw [runPair,runOne,Aperture.Code.runFirst]
  change encode (decode (decode (Encoded.seed b)).2).1
    (encode (decode (Encoded.seed b)).1 (test Encoded.bareDigits (n+1) (Encoded.seed b))+1) = _
  rw [ha,Encoded.seed,decoded,decoded]
  rfl

theorem validSeat {g d : Nat} (w : Word) :
    unary Wide.literalValid (Wide.seat g d (pack w)) = 1 ↔
      Code.legal g d start w = true := by
  simp only [Wide.literalValid,Wide.Dynamic.legal,Aperture.Code.zeroEq,Aperture.Code.rightEq,
    Aperture.Code.leftEq,Aperture.Code.varEq,Wide.seat,decoded,Wide.row,Nat.succ_ne_zero,
    ite_false,dynamicAccept,Aperture.Code.hdEq,Aperture.Code.tlEq,Nat.add_sub_cancel,decoded,unpack_pack]
  split <;> simp_all

/-- Following the actual raw control word through a ready prefix
leaves exactly the literal recognizer at the projected next state. -/
theorem legalSuffix {g d : Nat} (b : Raw.Body g d) (s : Raw.Config g d)
    (n : Nat) (h : Ready b s n) (tail : Word) :
    Code.legal g d (Raw.project s) (word b s n ++ tail) =
      Code.legal g d (Raw.project (after b s n)) tail := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have a : active s := h 0 (Nat.zero_lt_succ _)
    have t : Ready b (tick b s) n := fun j hj => h (j+1) (Nat.succ_lt_succ hj)
    have u := ih (tick b s) t
    cases s with
    | blocked => contradiction
    | run x k =>
      cases k with
      | nil => contradiction
      | cons op k =>
        rw [word,List.cons_append,Raw.project,List.map_cons,Code.legal,digit,
          after,← u,tick,Raw.stepMap]

theorem activeOfNext {g d : Nat} (s : Raw.Config g d) (a : Nat)
    (h : Code.legal g d (Raw.project s) [a] = true) : active s := by
  cases s with
  | blocked => contradiction
  | run x k =>
    cases k with
    | nil => contradiction
    | cons op k => trivial

theorem readyAll {g d : Nat} (b : Raw.Body g d)
    (accepted : ∀ n, unary Wide.literalValid (test Encoded.allGrades n (Encoded.seed b)) = 1) :
    ∀ n, Ready b start n := by
  intro n
  induction n with
  | zero => intro j h; omega
  | succ n ih =>
    obtain ⟨a,e⟩ := allExtends b n ih
    have p := accepted (n+1)
    rw [e,validSeat] at p
    have h : active (after b start n) :=
      activeOfNext _ a ((legalSuffix b start n ih [a]).symm.trans p)
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · exact ih j lt
    · exact h


#print axioms readyAll
end StockDriverReady
