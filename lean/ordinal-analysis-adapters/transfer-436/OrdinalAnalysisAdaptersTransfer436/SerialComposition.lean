import OrdinalAnalysis.RealizationTransfer
import OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursiveABI

/-! Search terms · PR composition | unary syntax substitution | pairing |
serial program indices

Composition manipulates finite syntax. No universal PR evaluator is
needed in the PR object language. -/

set_option autoImplicit false

namespace OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive

open Aperture.Bridge Aperture.Batch Aperture.Code
open Aperture.Graded.PrimitiveDescent.Index
open OrdinalAnalysis

/-- Decode an actual unary PR term. The default is unreachable on a
checked index. -/
def readUnary (i : Nat) : PR 1 := (decodePR 1 i).getD .zero

theorem readUnary_correct (i : Nat) (hi : abi.check i = true) (x : Nat) :
    unary (readUnary i) x = abi.denote i x := by
  change checkPR 1 i = true at hi
  change _ = evalPR 1 i (cons x Fin.elim0)
  cases h : decodePR 1 i with
  | none => simp [checkPR, h] at hi
  | some p => simp [readUnary, h, evalPR, unary]

def composition : abi.Composition where
  comp i j := serialFast (one (readUnary i) (readUnary j))
  checked _ _ _ _ := check_fastSerial _
  exact i j hi hj n := by
    rw [denote_fastSerial]
    change (one (readUnary i) (readUnary j)).eval _ = _
    rw [runOne, readUnary_correct _ hi]
    exact congrArg (abi.denote i) (readUnary_correct j hj n)

def pairMap : abi.PairMap pairDecode where
  lift i := serialFast (pair (one (readUnary i) first) (one (readUnary i) second))
  checked _ _ := check_fastSerial _
  exact i hi n := by
    rw [denote_fastSerial]
    change some (decodeFast ((pair (one (readUnary i) first)
      (one (readUnary i) second)).eval (cons n Fin.elim0))) =
      some (abi.denote i (decodeFast n).1, abi.denote i (decodeFast n).2)
    rw [decodeFast_eq, runPair, decoded, runOne, runOne, readUnary_correct _ hi,
      readUnary_correct _ hi, decodeFast_eq]
    exact congrArg some (congr (congrArg Prod.mk
      (congrArg (abi.denote i) (runFirst n))) (congrArg (abi.denote i) (runSecond n)))

open Capability.Realization

/-- Literal PR implementation of the option map used in
`RawFunctionRealization.map`. The failure code is zero on both sides.
The untagged codes may already exhaust all natural numbers. -/
def mapOption {A B : Type} {I : CodeEncoding A} {J : CodeEncoding B}
    {R : CodeEncoding (Option A)} {S : CodeEncoding (Option B)} {f : A → B}
    (F : TypedNumericalRealization abi I J f)
    (rn : R.encode none = 0) (rs : ∀ a, R.encode (some a) = I.encode a + 1)
    (sn : S.encode none = 0) (ss : ∀ b, S.encode (some b) = J.encode b + 1) :
    TypedNumericalRealization abi R S (Option.map f) where
  index := serialFast (chooseZero (.proj 0) .zero (inc (one (readUnary F.index) pred)))
  checked := check_fastSerial _
  exact a := by
    rw [denote_fastSerial]
    unfold unary
    rw [runChoose, runInc, runOne]
    change (if R.encode a = 0 then 0 else
      unary (readUnary F.index) (unary pred (R.encode a)) + 1) = _
    cases a with
    | none => rw [rn, ite_eq_left rfl]; exact sn.symm
    | some x =>
      rw [rs, ite_eq_right (Nat.succ_ne_zero _), runPred, Nat.add_sub_cancel,
        readUnary_correct _ F.checked, F.exact]
      exact (ss _).symm

end OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
