import L2LogicMathlib436.LiteralSyntaxCourse

set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal
open Aperture.Bridge Aperture.Code Aperture.KB ArithmeticCodingMathlib

def bit (b : Bool) : Nat := if b then 1 else 0

@[simp] theorem optionBit_get (o : Option Bool) :
  (o.map bit).getD 0=bit (o.getD false) := by cases o <;> rfl

def andPR {n : Nat} (p q : PR n) := chooseZero p .zero q
def orPR {n : Nat} (p q : PR n) := chooseZero p q (constant 1)
def lePR {n : Nat} (p q yes no : PR n) := ltIf q p no yes

theorem andPR_exact {n : Nat} (p q : PR n) (xs) :
    (andPR p q).eval xs=(if p.eval xs=0 then 0 else q.eval xs) := by
  simp [andPR,runChoose,PR.eval]

theorem orPR_exact {n : Nat} (p q : PR n) (xs) :
    (orPR p q).eval xs=(if p.eval xs=0 then q.eval xs else 1) := by
  simp [orPR,runChoose,runConstant]

theorem lePR_exact {n : Nat} (p q yes no : PR n) (xs) :
    (lePR p q yes no).eval xs=(if p.eval xs≤q.eval xs then yes.eval xs else no.eval xs) := by
  rw [lePR,runLt]
  by_cases h : p.eval xs≤q.eval xs
  · simp [h,Nat.not_lt_of_ge h]
  · simp [h,Nat.lt_of_not_ge h]

@[simp] theorem bit_and (p q : Bool) : (if bit p=0 then 0 else bit q)=bit (p&&q) := by cases p <;> rfl
@[simp] theorem bit_or (p q : Bool) : (if bit p=0 then bit q else 1)=bit (p||q) := by cases p <;> rfl

def arithStepPR : PR 3 := lePR tag (constant 2) (constant 1)
  (isTag 3 (andPR (back childL) (back childR))
    (isTag 4 (back body) (isTag 5 (back childR) .zero)))

def arithLiteral : PR 1 := two (paramCoursePR arithStepPR) (.proj 0) .zero

theorem arithStepPR_exact (n : Nat) (ls : List Bool) :
    step3 arithStepPR 0 n (pack (ls.map bit))=bit (arithFold.step () n ls) := by
  simp [arithStepPR,isTag,lePR_exact,andPR_exact,runEq,runConstant,step3,tag,body,childL,childR,runOne,
    runFirst,runSecond,back,lookupPrevExact,unpack_pack,PR.eval,FormFold.step,arithFold,decode_eq_unpair,
    previous,List.getD_eq_getElem?_getD]
  by_cases h2 : (unpair n).1≤2
  · simp [h2,bit]
  · by_cases h3 : (unpair n).1=3
    · simp_all
    · by_cases h4 : (unpair n).1=4
      · simp_all
      · by_cases h5 : (unpair n).1=5
        · simp_all
        · by_cases h6 : (unpair n).1≤6
          · have h : (unpair n).1=6 := by omega
            simp_all [bit]
          · have hne : (unpair n).1≠6:=by omega
            have h2' : ¬(unpair n).1≤2:=h2
            have h6' : ¬(unpair n).1≤6:=h6
            simp [h2',h3,h4,h5,h6',hne,bit]

theorem arithLiteral_exact (n : Nat) : unary arithLiteral n=bit (arithRaw () n) := by
  rw [arithLiteral,unary,runTwo]
  change test (paramCoursePR arithStepPR) n 0=_
  exact courseExact (fun _ : Unit=>0) bit arithStepPR arithFold.step (fun _=>arithStepPR_exact) () n

def setFreeStepPR : PR 3 := lePR tag (constant 2)
  (isTag 2 (eqIf (.proj 0) childR (constant 1) .zero) .zero)
  (isTag 3 (orPR (back childL) (back childR))
    (isTag 4 (back body) (isTag 5 (back childR)
      (isTag 6 (eqIf (.proj 0) childL .zero (back childR)) .zero))))

def setFreeLiteral : PR 2 := two (paramCoursePR setFreeStepPR) (.proj 1) (.proj 0)

theorem setFreeStepPR_exact (X n : Nat) (ls : List Bool) :
    step3 setFreeStepPR X n (pack (ls.map bit))=bit (setFreeFold.step X n ls) := by
  simp [setFreeStepPR,isTag,lePR_exact,orPR_exact,runEq,runConstant,step3,tag,body,childL,childR,runOne,
    runFirst,runSecond,back,lookupPrevExact,unpack_pack,PR.eval,FormFold.step,setFreeFold,decode_eq_unpair,
    previous,List.getD_eq_getElem?_getD]
  by_cases h2 : (unpair n).1≤2
  · by_cases ht : (unpair n).1=2 <;> by_cases he : X=(unpair (unpair n).2).2 <;> simp [h2,ht,he,bit]
  · by_cases h3 : (unpair n).1=3
    · simp_all
    · by_cases h4 : (unpair n).1=4
      · simp_all
      · by_cases h5 : (unpair n).1=5
        · simp_all
        · by_cases h6 : (unpair n).1≤6
          · have h : (unpair n).1=6 := by omega
            by_cases he : X=(unpair (unpair n).2).1 <;> simp_all [bit]
          · have hne : (unpair n).1≠6:=by omega
            have h2' : ¬(unpair n).1≤2:=h2
            have h6' : ¬(unpair n).1≤6:=h6
            simp [h2',h3,h4,h5,h6',hne,bit]

theorem setFreeLiteral_exact (X n : Nat) : test setFreeLiteral X n=bit (setFree X n) := by
  rw [setFreeLiteral,test,runTwo]
  change test (paramCoursePR setFreeStepPR) n X=_
  exact courseExact id bit setFreeStepPR setFreeFold.step setFreeStepPR_exact X n

#print axioms arithLiteral_exact
#print axioms setFreeLiteral_exact
end L2Logic.CodedOmega.Literal
