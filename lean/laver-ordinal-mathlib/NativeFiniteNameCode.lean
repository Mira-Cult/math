import NativeFiniteReaderCode
import NativeExactMasterRankSelector
namespace NativeQuery.NativeFiniteReader
open Aperture.Bridge Aperture.Code Aperture.Batch
open NativeLongAsk.FinitePlan.Numeric HistoricalCodec
open NativeQuery.LocalMasterSelector

def badCountPR : PR 1 :=
  .recN .zero (chooseZero (one goodCode (.proj 1)) (inc (.proj 0)) (.proj 0))
theorem badCountExact (a : Nat) : unary badCountPR a=badCount a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change (chooseZero (one goodCode (.proj 1)) (inc (.proj 0)) (.proj 0) : PR 2).eval
      (cons (unary badCountPR a) (cons a Fin.elim0))=_
    rw [runChoose,runOne,runInc]
    change (if unary goodCode a=0 then unary badCountPR a+1 else unary badCountPR a)=_
    rw [ih]
    unfold badCount
    rw [List.range_succ,List.filter_append,List.length_append]
    by_cases h : unary goodCode a=0 <;> simp [h]
def masterFinitePR : PR 1 := one finiteReaderCodePR badCountPR
def gradeFinitePR : PR 1 := one finiteReaderCodePR second

theorem masterFiniteExact (a : Nat) (h : ¬Good a) :
    unary masterFinitePR a=tCode (NativeQuery.LocalMasterSelector.selectTerm a) := by
  unfold masterFinitePR NativeQuery.LocalMasterSelector.selectTerm
  rw [ite_eq_right h,NativeQuery.NativeFiniteReader.scriptTerm,
    show unary (one finiteReaderCodePR badCountPR) a=unary finiteReaderCodePR (unary badCountPR a) from runOne _ _ _,
    badCountExact,finiteReaderCodeExact]

theorem gradeFiniteExact (g a : Nat) (h : (decode a).1=0) :
    unary gradeFinitePR a=tCode (NativeQuery.GradeRankSelector.selectTerm g a) := by
  unfold gradeFinitePR NativeQuery.GradeRankSelector.selectTerm
  rw [ite_eq_left h,NativeQuery.NativeFiniteReader.scriptTerm,
    show unary (one finiteReaderCodePR second) a=unary finiteReaderCodePR (unary second a) from runOne _ _ _,
    runSecond,finiteReaderCodeExact]
#print axioms badCountExact
#print axioms masterFiniteExact
#print axioms gradeFiniteExact
end NativeQuery.NativeFiniteReader
