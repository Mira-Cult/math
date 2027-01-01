import GradedClocks.GraphMarker
import ArithmeticCoding.WordIndex

/-! # Rootless graph histories in the fair physical chart

Search terms · Laver marker order | Kleene–Brouwer comparison | PR embedding |
receipt address | graph history lift

The graph's `liftedLiteralStep` covers a single edge. For arbitrary histories
a comparison can also occur at the first differing digit. The diagonal
schedule is strictly increasing there. In the rootless coding the word
occupies slot `n+1`. The numerical map computes the length itself.
-/
set_option autoImplicit false
namespace Aperture.MarkerAddress.Graph
open Bridge Code Batch

private theorem diagonalLt {i j : Nat} (h : i < j) : repeatIndex i < repeatIndex j :=
  encode_lt_left h (Nat.le_of_lt h)

theorem liftWordCompare (u v : KB.Word) :
    KB.before (indexWord (liftWord u)) (indexWord (liftWord v)) = KB.before u v := by
  induction u generalizing v with
  | nil => rfl
  | cons i u ih =>
    cases v with
    | nil => rfl
    | cons j v =>
      change KB.before (repeatIndex i :: indexWord (liftWord u))
        (repeatIndex j :: indexWord (liftWord v)) = _
      rcases Nat.lt_trichotomy i j with h|h|h
      · simp [KB.before, h, diagonalLt h]
      · subst j
        simp [KB.before, ih]
      · simp [KB.before, Nat.not_lt_of_ge (Nat.le_of_lt h), beq_eq_false_iff_ne.mpr (Nat.ne_of_gt h),
          Nat.not_lt_of_ge (Nat.le_of_lt (diagonalLt h)), beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (diagonalLt h))]

def liftCode (n : Nat) := encodePath (liftWord (KB.unpack (n+1)))

theorem liftLegal {n : Nat} (h : KB.valid (Graded.capOmega true) (KB.unpack (n+1))) :
    validCode interface 0 (liftCode n) = true := by
  simp only [validCode, liftCode, pathRoundtrip, valid, liftedCheck _ h,
    Option.isSome_some, Bool.or_true]

theorem liftInjective {a b : Nat}
    (ha : KB.valid (Graded.capOmega true) (KB.unpack (a+1)))
    (hb : KB.valid (Graded.capOmega true) (KB.unpack (b+1)))
    (e : liftCode a = liftCode b) : a = b := by
  have h := congrArg (fun n => check interface 0 (decodePath n)) e
  simp only [liftCode, pathRoundtrip, liftedCheck _ ha, liftedCheck _ hb,
    KB.pack_unpack, Option.some.injEq, Nat.add_right_cancel_iff] at h
  exact h

theorem liftCompare {a b : Nat}
    (ha : KB.valid (Graded.capOmega true) (KB.unpack (a+1)))
    (hb : KB.valid (Graded.capOmega true) (KB.unpack (b+1))) :
    beforeCode interface 0 (liftCode a) (liftCode b) =
      KB.earlier (Graded.capOmega true) (a+1) (b+1) := by
  have high (n : Nat) : ¬liftCode n < 2 := by simp [liftCode, encodePath]
  simp only [beforeCode, liftLegal ha, liftLegal hb, high, ite_true, ite_false]
  simp only [liftCode, pathRoundtrip, liftWordCompare, KB.earlier, ha, hb, Bool.true_and, ite_true]

def liftCodePR : PR 1 :=
  let slot := inc (.proj 0 : PR 1)
  two liftWordPR (one wordLengthPR slot) slot

theorem liftCodeExact (n : Nat) : unary liftCodePR n = liftCode n := by
  unfold unary liftCodePR
  rw [runTwo, runOne]
  change test liftWordPR (unary wordLengthPR (n+1)) (n+1) = _
  have len := wordLengthExact (KB.unpack (n+1))
  rw [KB.pack_unpack] at len
  have eq := liftWordExact (KB.unpack (n+1))
  rw [KB.pack_unpack] at eq
  rw [len, eq]
  rfl

/-- Zero signals rejection. A success is the successor of the marker address. -/
def checkedLiftPR : PR 1 := chooseZero Graded.Wide.literalValid .zero (inc liftCodePR)

theorem checkedLiftExact (n : Nat) : unary checkedLiftPR n =
    if KB.valid (Graded.capOmega true) (KB.unpack (n+1)) then liftCode n + 1 else 0 := by
  unfold unary checkedLiftPR
  rw [runChoose, runInc]
  change (if unary Graded.Wide.literalValid n = 0 then 0 else unary liftCodePR n + 1) = _
  rw [Graded.Wide.literalValidEq, liftCodeExact]
  split <;> simp

end Aperture.MarkerAddress.Graph
