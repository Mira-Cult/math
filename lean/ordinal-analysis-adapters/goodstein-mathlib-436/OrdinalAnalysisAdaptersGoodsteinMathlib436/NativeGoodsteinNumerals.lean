import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinDivision
import PRALogic.ModelAutomation.ActualParamCourse
import OrdinalAnalysisAdaptersGoodsteinMathlib436.MarkerPR

/-! Literal primitive-recursive realization of the unchanged hereditary
numeral simulator. The model recurrence shares exactly the same syntax. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein
open Aperture Bridge Code Batch KB
open L2Logic.CodedOmega.Literal
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed

def powerProgram : PR 2 := .recN (constant 1) (two timesPR (.proj 0) (.proj 2))
def digitProgram : PR 3 :=
  two remainder (two quotientProgram (.proj 1) (two powerProgram (.proj 2) (.proj 0))) (.proj 0)
-- Power inputs [exponent,base]; digit inputs [base,number,exponent].
theorem runTimes (a b:Nat) : test timesPR a b=a*b := by
  induction a with
  | zero=>simp [timesPR,test,PR.eval,cons]
  | succ a ih=>
    change (add (.proj 0) (.proj 2) : PR 3).eval (cons (test timesPR a b) (cons a (cons b Fin.elim0)))=_
    rw [runAdd,ih,Nat.succ_mul];rfl

theorem runPower (e b:Nat) : test powerProgram e b=b^e := by
  induction e with
  | zero=>rfl
  | succ e ih=>
    change (two timesPR (.proj 0) (.proj 2) : PR 3).eval (cons (test powerProgram e b) (cons e (cons b Fin.elim0)))=_
    rw [runTwo,runTimes,ih,Nat.pow_succ];rfl

theorem runDigit (b n e:Nat) : step3 digitProgram b n e=n/b^e%b := by
  unfold step3 digitProgram
  rw [runTwo,runRem,runTwo,runQuotient,runTwo,runPower]
  rfl

def weightedDigit : PR 3 :=
  let bc:=one first (.proj 2)
  let nt:=one second (.proj 2)
  let n:=one first nt
  let tab:=one second nt
  let b:=one first bc
  let c:=one second bc
  let d:=three digitProgram b n (.proj 1)
  let old:=lookupPrev tab n (.proj 1)
  two timesPR d (two powerProgram old c)

def sumProgram : PR 2 := .recN .zero (add (.proj 0) weightedDigit)

def changeStep : PR 3 :=
  two sumProgram (.proj 1) (pair (.proj 0) (pair (.proj 1) (.proj 2)))

def changeProgram : PR 2 := paramCoursePR changeStep

theorem weightedDigitExact (acc e b c n tab:Nat) :
    step3 weightedDigit acc e (encode (encode b c) (encode n tab)) =
      n/b^e%b * c^(((unpack tab)[n-1-e]?).getD 0) := by
  unfold step3 weightedDigit
  rw [runTwo,runTimes,runThree]
  change step3 digitProgram _ _ _ * _=_
  rw [runDigit,runTwo,runPower,lookupPrevExact]
  simp only [runOne,runFirst,runSecond,PR.eval]
  change (decode (decode (encode (encode b c) (encode n tab))).2).1 /
    (decode (decode (encode (encode b c) (encode n tab))).1).1 ^ e %
    (decode (decode (encode (encode b c) (encode n tab))).1).1 *
    (decode (decode (encode (encode b c) (encode n tab))).1).2 ^
      (((unpack (decode (decode (encode (encode b c) (encode n tab))).2).2)[(decode (decode (encode (encode b c) (encode n tab))).2).1-1-e]?).getD 0)=_
  simp only [decoded]

theorem sumExact (k b c n tab:Nat) :
    test sumProgram k (encode (encode b c) (encode n tab)) =
      ((List.range k).map (fun e=>n/b^e%b*c^(((unpack tab)[n-1-e]?).getD 0))).sum := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    change (add (.proj 0) weightedDigit : PR 3).eval
      (cons (test sumProgram k (encode (encode b c) (encode n tab))) (cons k (cons (encode (encode b c) (encode n tab)) Fin.elim0)))=_
    rw [runAdd]
    change test sumProgram k _ + step3 weightedDigit _ k _=_
    rw [ih,weightedDigitExact,List.range_succ,List.map_append,List.sum_append]
    simp

theorem changeExact (b c n:Nat) : test changeProgram n (encode b c)=baseChange (b,c) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih=>
    unfold changeProgram
    rw [paramCoursePR_exact]
    unfold step3 changeStep
    rw [runTwo,runPair,runPair]
    change test sumProgram n (encode (encode b c) (encode n (pack (paramTable changeStep (encode b c) n))))=_
    rw [sumExact,pureDigitRecurrence]
    simp only [unpack_pack]
    congr 1
    apply List.map_congr_left
    intro e he
    rw [paramPrevious _ _ _ _ (List.mem_range.mp he)]
    change n/b^e%b*c^(test changeProgram e (encode b c))=_
    rw [ih e (List.mem_range.mp he)]

def towerProgram : PR 2 := .recN (constant 1) (two powerProgram (.proj 0) (.proj 2))

theorem towerExact (n b:Nat):test towerProgram n b=tower b n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change (two powerProgram (.proj 0) (.proj 2) : PR 3).eval (cons (test towerProgram n b) (cons n (cons b Fin.elim0)))=_
    rw [runTwo,runPower,ih];rfl

def initialLiteral : PR 1 := two towerProgram (inc (.proj 0)) (inc (inc (.proj 0)))
def moveLiteral : PR 3 :=
  let b := add (inc (inc (.proj 2))) (.proj 1)
  one pred (two changeProgram (.proj 0) (pair b (inc b)))
def runLiteral : PR 2 := .recN initialLiteral moveLiteral

theorem literalRunExact (n i:Nat) : test runLiteral i n=run n i := by
  induction i with
  | zero=>
    change unary initialLiteral n=initial n
    unfold unary initialLiteral
    rw [runTwo,runInc,runInc,runInc,towerExact];rfl
  | succ i ih=>
    change moveLiteral.eval (cons (test runLiteral i n) (cons i (cons n Fin.elim0)))=_
    unfold moveLiteral
    rw [runOne,runPred,runTwo,runPair,runInc]
    change test changeProgram (test runLiteral i n) (encode _ _) - 1=_
    rw [runAdd,runInc,runInc,changeExact,ih];rfl

#print axioms changeExact
#print axioms literalRunExact
end OrdinalProperties.Goodstein
