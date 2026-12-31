import L2LogicMathlib436.LiteralSyntaxCourse
import L2LogicMathlib436.AssignmentNumeric

/-! The literal numerical assignment lookup and term-evaluation programs,
with defining computation proofs for the exact original raw codes. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal
open Aperture.Bridge Aperture.Code Aperture.KB ArithmeticCodingMathlib

def lookupStepPR : PR 3 := chooseZero (.proj 1) .zero
  (eqIf (one first (hd (.proj 1))) (.proj 0) (one second (hd (.proj 1))) (back (tl (.proj 1))))

def lookupLiteral : PR 2 := two (paramCoursePR lookupStepPR) (.proj 0) (.proj 1)

theorem lookupStepPR_zero (x : Nat) :
    step3 lookupStepPR x 0 (pack (paramTable lookupStepPR x 0))=0 := by
  simp [lookupStepPR,step3,runChoose,PR.eval]

theorem lookupStepPR_succ (x n : Nat) :
    step3 lookupStepPR x (n+1) (pack (paramTable lookupStepPR x (n+1))) =
      if (unpair (unpair n).1).1=x then (unpair (unpair n).1).2
      else test (paramCoursePR lookupStepPR) (unpair n).2 x := by
  have hsmall : (unpair n).2<n+1 := Aperture.KB.small n
  simp [lookupStepPR,step3,runChoose,runEq,runOne,runFirst,runSecond,runHd,runTl,
    PR.eval,decode_eq_unpair,back,lookupPrevExact,unpack_pack]
  have h:=paramPrevious lookupStepPR x (n+1) (unpair n).2 hsmall
  rw [show n+1-1-(unpair n).2=n-(unpair n).2 by omega] at h
  change (if (unpair (unpair n).1).1=x then (unpair (unpair n).1).2 else
    ((paramTable lookupStepPR x (n+1))[n-(unpair n).2]?).getD 0)=_
  rw [h]
  rfl

theorem lookupLiteral_exact (a x : Nat) : test lookupLiteral a x=lookupRaw a x := by
  rw [lookupLiteral,test,runTwo]
  change test (paramCoursePR lookupStepPR) a x=_
  induction a using Nat.strongRecOn with
  | ind a ih=>
    rw [paramCoursePR_exact]
    cases a with
    | zero=>rw [lookupStepPR_zero]; simp [lookupRaw,unpack]
    | succ n =>
      rw [lookupStepPR_succ]
      have h : lookupRaw (n+1) x=(if (unpair (unpair n).1).1=x then (unpair (unpair n).1).2
          else lookupRaw (unpair n).2 x) := by
        unfold lookupRaw
        rw [unpack,List.foldr_cons]
      rw [h,ih _ (Aperture.KB.small n)]

def timesPR : PR 2 := .recN .zero (add (.proj 0) (.proj 2))
theorem timesPR_exact (a b : Nat) : test timesPR a b=a*b := by
  induction a with
  | zero=>change 0=0*b; simp
  | succ a ih=>
    change (add (.proj 0) (.proj 2) : PR 3).eval
      (cons (test timesPR a b) (cons a (cons b Fin.elim0)))=_
    rw [runAdd]
    change test timesPR a b+b=_
    rw [ih,Nat.succ_mul]

def termEvalStepPR : PR 3 :=
  isTag 0 (two lookupLiteral (.proj 0) body)
    (isTag 1 .zero
      (isTag 2 (inc (back body))
        (isTag 3 (add (back childL) (back childR))
          (isTag 4 (two timesPR (back childL) (back childR)) .zero))))

def evalTermLiteral : PR 2 := two (paramCoursePR termEvalStepPR) (.proj 1) (.proj 0)

theorem termEvalStepPR_exact (a n : Nat) (ls : List Nat) :
    step3 termEvalStepPR a n (pack (ls.map id))=termEvalFold.step a n ls := by
  simp [termEvalStepPR,isTag,runEq,runConstant,step3,tag,body,childL,childR,runOne,runFirst,runSecond,
    back,lookupPrevExact,unpack_pack,runInc,runAdd,runTwo,lookupLiteral_exact,timesPR_exact,PR.eval,
    TermFold.step,termEvalFold,decode_eq_unpair,previous,List.getD_eq_getElem?_getD]

theorem evalTermLiteral_exact (a n : Nat) : test evalTermLiteral a n=evalTermRaw a n := by
  rw [evalTermLiteral,test,runTwo]
  change test (paramCoursePR termEvalStepPR) n a=_
  exact courseExact id id termEvalStepPR termEvalFold.step termEvalStepPR_exact a n

#print axioms lookupLiteral_exact
#print axioms evalTermLiteral_exact
end L2Logic.CodedOmega.Literal
