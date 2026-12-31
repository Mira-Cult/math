import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinNumeralModel
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeCNFModelTrans

/-! The literal CNF readout of the exact numerical Goodstein simulator:
the existing raw code and its existing comparator, on every numeric input. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein
open Aperture Bridge Code Batch KB
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric

def repeatProgram : PR 2 := .recN (one second (.proj 0))
  (inc (pair (one first (.proj 2)) (.proj 0)))
def foldDigitStep : PR 3 :=
  let b:=one first (.proj 2)
  let nt:=one second (.proj 2)
  let n:=one first nt
  let tab:=one second nt
  let d:=three digitProgram b n (.proj 1)
  let old:=lookupPrev tab n (.proj 1)
  two repeatProgram d (pair old (.proj 0))
def foldDigitProgram : PR 2 := .recN .zero foldDigitStep
def readoutStep : PR 3 :=
  two foldDigitProgram (.proj 1) (pair (.proj 0) (pair (.proj 1) (.proj 2)))
def readoutProgram : PR 2 := paramCoursePR readoutStep
def markerProgram : PR 2 := two readoutProgram (two runLiteral (.proj 1) (.proj 0))
  (add (inc (inc (.proj 0))) (.proj 1))

theorem repeatExact (e r k:Nat) :
    test repeatProgram k (encode e r)=repeatCode e r k := by
  induction k with
  | zero=>
    change unary second (encode e r)=r
    rw [runSecond,decoded]
  | succ k ih=>
    change (inc (pair (one first (.proj 2)) (.proj 0)) : PR 3).eval
      (cons (test repeatProgram k (encode e r)) (cons k (cons (encode e r) Fin.elim0)))=_
    rw [runInc,runPair,runOne]
    change encode (unary first (encode e r)) (test repeatProgram k (encode e r))+1=_
    rw [runFirst,decoded,ih];rfl

theorem foldDigitStepExact (acc e b n tab:Nat) :
    step3 foldDigitStep acc e (encode b (encode n tab))=
      repeatCode (((unpack tab)[n-1-e]?).getD 0) acc (digit b n e) := by
  unfold step3 foldDigitStep
  rw [runTwo,runThree,runPair]
  change test repeatProgram (step3 digitProgram _ _ _) (encode _ acc)=_
  rw [repeatExact,runDigit,lookupPrevExact]
  simp only [runOne,runFirst,runSecond,PR.eval]
  change repeatCode (((unpack (decode (decode (encode b (encode n tab))).2).2)[(decode (decode (encode b (encode n tab))).2).1-1-e]?).getD 0)
    acc ((decode (decode (encode b (encode n tab))).2).1/(decode (encode b (encode n tab))).1^e%(decode (encode b (encode n tab))).1)=_
  simp only [decoded,digit]

theorem historyGetD (b n e:Nat) (h:e<n) : (historyCodes b n).getD e 0=readoutCode b e:=by
  induction n with
  | zero=>omega
  | succ n ih=>
    by_cases eq:e=n
    · subst e
      simp [historyCodes,readoutCode,show (historyCodes b n).length=n from by
        rw [historyCodesExact];simp [termHistoryExact]]
    · have lt:e<n:=by omega
      have len:(historyCodes b n).length=n:=by rw [historyCodesExact];simp [termHistoryExact]
      rw [historyCodes,List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa [len] using lt),←List.getD_eq_getElem?_getD]
      exact ih lt

theorem foldDigitExact (b n k:Nat) (h:k≤n)
    (hyp:∀ e<n,test readoutProgram e b=readoutCode b e) :
    test foldDigitProgram k (encode b (encode n (pack (paramTable readoutStep b n))))=
      digitCodes b n (historyCodes b n) k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    change step3 foldDigitStep
       (test foldDigitProgram k (encode b (encode n (pack (paramTable readoutStep b n)))))
       k (encode b (encode n (pack (paramTable readoutStep b n))))=_
    rw [foldDigitStepExact,ih (by omega),unpack_pack,paramPrevious _ _ _ _ (by omega)]
    change repeatCode (test readoutProgram k b) _ _ = _
    rw [hyp k (by omega),digitCodes,historyGetD b n k (by omega)]

theorem readoutLiteralExact (b n:Nat) : test readoutProgram n b=readoutCode b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih=>
    unfold readoutProgram
    rw [paramCoursePR_exact]
    unfold step3 readoutStep
    rw [runTwo,runPair,runPair]
    change test foldDigitProgram n (encode b (encode n (pack (paramTable readoutStep b n))))=_
    exact foldDigitExact b n n (Nat.le_refl _) ih

theorem markerLiteralExact (n i:Nat) : test markerProgram n i=markerCode n i:=by
  unfold markerProgram test
  rw [runTwo,runTwo]
  change test readoutProgram (test runLiteral i n) _=_
  rw [literalRunExact,runAdd,runInc,runInc,readoutLiteralExact]
  rfl

#print axioms readoutLiteralExact
#print axioms markerLiteralExact
end OrdinalProperties.Goodstein
