import ArithmeticCoding.ParametricCourse
import ArithmeticCoding.IndexedCourse
import L2LogicMathlib436.SyntaxChecks

/-! Explicit PR realization of the actual numerical syntax-course
functions. No selection from extensional PR existence. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal
open Aperture.Bridge Aperture.Code Aperture.KB ArithmeticCodingMathlib

theorem courseTableExact {A B : Type} (arg : A→Nat) (value : B→Nat)
    (s : PR 3) (f : A→Nat→List B→B)
    (spec : ∀ a n ls, step3 s (arg a) n (pack (ls.map value))=value (f a n ls)) (a : A) (n : Nat) :
    paramTable s (arg a) n=(courseTable f a n).map value := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [paramTable,courseTable,ih,List.map_cons,spec]

theorem courseExact {A B : Type} (arg : A→Nat) (value : B→Nat)
    (s : PR 3) (f : A→Nat→List B→B)
    (spec : ∀ a n ls, step3 s (arg a) n (pack (ls.map value))=value (f a n ls)) (a : A) (n : Nat) :
    test (paramCoursePR s) n (arg a)=value (courseValue f a n) := by
  rw [paramCoursePR_exact,courseTableExact arg value s f spec,spec]
  rfl

@[simp] theorem cons3zero (a b c : Nat) : cons a (cons b (cons c Fin.elim0)) 0=a := rfl
@[simp] theorem cons3one (a b c : Nat) : cons a (cons b (cons c Fin.elim0)) 1=b := rfl
@[simp] theorem cons3two (a b c : Nat) : cons a (cons b (cons c Fin.elim0)) 2=c := rfl
@[simp] theorem cons3first (a b c : Nat) : Fin.cases a (cons b (cons c Fin.elim0)) 0=a := rfl
@[simp] theorem cons3second (a b c : Nat) : Fin.cases a (cons b (cons c Fin.elim0)) 1=b := rfl
@[simp] theorem cons3third (a b c : Nat) : Fin.cases a (cons b (cons c Fin.elim0)) 2=c := rfl
theorem decode_eq_unpair (n : Nat) : Aperture.Batch.decode n=unpair n := rfl

def tag : PR 3 := one first (.proj 1)
def body : PR 3 := one second (.proj 1)
def childL : PR 3 := one first body
def childR : PR 3 := one second body
def back (p : PR 3) : PR 3 := lookupPrev (.proj 2) (.proj 1) p
def isTag (i : Nat) (yes no : PR 3) : PR 3 := eqIf tag (constant i) yes no

def liftHeightPR {n : Nat} (a : PR n) := chooseZero a .zero (inc a)
def joinHeightPR {n : Nat} (a b : PR n) :=
  chooseZero a .zero (chooseZero b .zero (inc (ltIf a b b a)))

theorem liftHeightPR_exact {n : Nat} (a : PR n) (xs) :
    (liftHeightPR a).eval xs=liftHeight (a.eval xs) := by
  simp [liftHeightPR,liftHeight,runChoose,runInc,PR.eval]

theorem joinHeightPR_exact {n : Nat} (a b : PR n) (xs) :
    (joinHeightPR a b).eval xs=joinHeight (a.eval xs) (b.eval xs) := by
  simp only [joinHeightPR,joinHeight,runChoose,runInc,runLt,PR.eval]
  by_cases ha : a.eval xs=0 <;> by_cases hb : b.eval xs=0 <;> by_cases hc : a.eval xs<b.eval xs <;> simp [ha,hb,hc] <;> omega

def termHeightStepPR : PR 3 := isTag 0 (constant 1)
  (isTag 1 (chooseZero body (constant 1) .zero)
    (isTag 2 (liftHeightPR (back body))
      (isTag 3 (joinHeightPR (back childL) (back childR))
        (isTag 4 (joinHeightPR (back childL) (back childR)) .zero))))

def termHeightLiteral : PR 1 := two (paramCoursePR termHeightStepPR) (.proj 0) .zero

theorem termHeightStepPR_exact (n : Nat) (ls : List Nat) :
    step3 termHeightStepPR 0 n (pack (ls.map id))=termStep () n ls := by
  simp [termHeightStepPR,isTag,runEq,runConstant,step3,tag,body,childL,childR,runOne,runFirst,runSecond,
    back,lookupPrevExact,unpack_pack,runChoose,PR.eval,termStep,decode_eq_unpair,previous,
    liftHeightPR_exact,joinHeightPR_exact,List.getD_eq_getElem?_getD]
  by_cases h0 : (unpair n).1=0 <;> by_cases h1 : (unpair n).1=1 <;> by_cases h2 : (unpair n).1=2 <;> by_cases h3 : (unpair n).1=3 <;> by_cases h4 : (unpair n).1=4 <;> simp [h0,h1,h2,h3,h4]

theorem termHeightLiteral_exact (n : Nat) : unary termHeightLiteral n=termHeightCode n := by
  rw [termHeightLiteral,unary,runTwo]
  change test (paramCoursePR termHeightStepPR) n 0=_
  exact courseExact (fun _ : Unit=>0) id termHeightStepPR termStep (fun _=>termHeightStepPR_exact) () n

def formHeightStepPR : PR 3 :=
  isTag 0 (joinHeightPR (one termHeightLiteral childL) (one termHeightLiteral childR))
  (isTag 1 (joinHeightPR (one termHeightLiteral childL) (one termHeightLiteral childR))
    (isTag 2 (liftHeightPR (one termHeightLiteral childL))
      (isTag 3 (joinHeightPR (back childL) (back childR))
       (isTag 4 (liftHeightPR (back body))
        (isTag 5 (liftHeightPR (back childR)) (isTag 6 (liftHeightPR (back childR)) .zero))))))

def formHeightLiteral : PR 1 := two (paramCoursePR formHeightStepPR) (.proj 0) .zero

theorem formHeightStepPR_exact (n : Nat) (ls : List Nat) :
    step3 formHeightStepPR 0 n (pack (ls.map id))=formStep () n ls := by
  simp [formHeightStepPR,isTag,runEq,runConstant,step3,tag,body,childL,childR,runOne,runFirst,runSecond,
    back,lookupPrevExact,unpack_pack,PR.eval,formStep,decode_eq_unpair,previous,
    liftHeightPR_exact,joinHeightPR_exact,List.getD_eq_getElem?_getD,termHeightLiteral_exact]
  by_cases h0 : (unpair n).1=0 <;> by_cases h1 : (unpair n).1=1 <;> by_cases h2 : (unpair n).1=2 <;> by_cases h3 : (unpair n).1=3 <;> by_cases h4 : (unpair n).1=4 <;> by_cases h5 : (unpair n).1=5 <;> by_cases h6 : (unpair n).1=6 <;> simp [h0,h1,h2,h3,h4,h5,h6]

theorem formHeightLiteral_exact (n : Nat) : unary formHeightLiteral n=formHeightCode n := by
  rw [formHeightLiteral,unary,runTwo]
  change test (paramCoursePR formHeightStepPR) n 0=_
  exact courseExact (fun _ : Unit=>0) id formHeightStepPR formStep (fun _=>formHeightStepPR_exact) () n

#print axioms termHeightLiteral_exact
#print axioms formHeightLiteral_exact
end L2Logic.CodedOmega.Literal
