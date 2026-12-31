import L2LogicMathlib436.LiteralSyntaxBoolean

/-! Explicit primitive-recursive implementations of the original
raw-code occurrence and substitution folds. Parameter pairs use the
same numerical pairing as the formula codes. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal
open Aperture.Bridge Aperture.Code Aperture.KB ArithmeticCodingMathlib

def parameterL : PR 3 := one first (.proj 0)
def parameterR : PR 3 := one second (.proj 0)

def boolNot {n : Nat} (p : PR n) := chooseZero p (constant 1) .zero

def termOccursStepPR : PR 3 := isTag 0 (eqIf (.proj 0) body (constant 1) .zero)
  (isTag 1 .zero (isTag 2 (back body)
    (isTag 3 (orPR (back childL) (back childR))
      (isTag 4 (orPR (back childL) (back childR)) .zero))))

def termOccursLiteral : PR 2 := two (paramCoursePR termOccursStepPR) (.proj 1) (.proj 0)

theorem termOccursStepExact (x n : Nat) (ls : List Bool) :
    step3 termOccursStepPR x n (pack (ls.map bit))=bit (termOccursFold.step x n ls) := by
  simp [termOccursStepPR,orPR_exact,runEq,runConstant,step3,tag,body,childL,childR,runOne,
    runFirst,runSecond,back,lookupPrevExact,unpack_pack,PR.eval,TermFold.step,termOccursFold,
    isTag,decode_eq_unpair,previous,List.getD_eq_getElem?_getD]
  by_cases h0 : (unpair n).1=0
  · by_cases he:x=(unpair n).2 <;> simp [h0,he,bit]
  · by_cases h1 : (unpair n).1=1 <;> by_cases h2 : (unpair n).1=2 <;>
      by_cases h3 : (unpair n).1=3 <;> by_cases h4 : (unpair n).1=4 <;> simp [h0,h1,h2,h3,h4,bit]

theorem termOccursLiteralExact (x n : Nat) :
    test termOccursLiteral x n=bit (termOccurs x n) := by
  rw [termOccursLiteral,test,runTwo]
  change test (paramCoursePR termOccursStepPR) n x=_
  exact courseExact id bit termOccursStepPR termOccursFold.step termOccursStepExact x n

def termSubStepPR : PR 3 := isTag 0 (eqIf parameterL body parameterR (Aperture.Code.pair (constant 0) body))
  (isTag 1 (chooseZero body (Aperture.Code.pair (constant 1) .zero) .zero)
    (isTag 2 (Aperture.Code.pair (constant 2) (back body))
      (isTag 3 (Aperture.Code.pair (constant 3) (Aperture.Code.pair (back childL) (back childR)))
        (isTag 4 (Aperture.Code.pair (constant 4) (Aperture.Code.pair (back childL) (back childR))) .zero))))

def pairParameter (a : Nat×Nat) : Nat := L2Logic.CodedOmega.pair a.1 a.2

def termSubLiteral : PR 2 := two (paramCoursePR termSubStepPR) (.proj 1) (.proj 0)

theorem termSubStepExact (a : Nat×Nat) (n : Nat) (ls : List Nat) :
    step3 termSubStepPR (pairParameter a) n (pack (ls.map id))=termSubFold.step a n ls := by
  simp [termSubStepPR,isTag,runEq,runConstant,step3,tag,body,childL,childR,runOne,runFirst,runSecond,
    parameterL,parameterR,pairParameter,back,lookupPrevExact,unpack_pack,PR.eval,TermFold.step,termSubFold,
    decode_eq_unpair,previous,List.getD_eq_getElem?_getD,runPair,runChoose]

theorem termSubLiteralExact (x t n : Nat) :
    test termSubLiteral (L2Logic.CodedOmega.pair x t) n=termSub (x,t) n := by
  rw [termSubLiteral,test,runTwo]
  change test (paramCoursePR termSubStepPR) n (pairParameter (x,t))=_
  exact courseExact pairParameter id termSubStepPR termSubFold.step termSubStepExact (x,t) n

def numFreeStepPR : PR 3 := lePR tag (constant 2)
  (orPR (two termOccursLiteral (.proj 0) childL)
    (isTag 2 .zero (two termOccursLiteral (.proj 0) childR)))
  (isTag 3 (orPR (back childL) (back childR))
    (isTag 4 (back body) (isTag 5 (eqIf (.proj 0) childL .zero (back childR))
      (isTag 6 (back childR) .zero))))

def numFreeLiteral : PR 2 := two (paramCoursePR numFreeStepPR) (.proj 1) (.proj 0)

theorem numFreeStepExact (x n : Nat) (ls : List Bool) :
    step3 numFreeStepPR x n (pack (ls.map bit))=bit (numFreeFold.step x n ls) := by
  simp [numFreeStepPR,isTag,lePR_exact,orPR_exact,runEq,runConstant,step3,tag,body,childL,childR,runOne,
    runFirst,runSecond,runTwo,termOccursLiteralExact,back,lookupPrevExact,unpack_pack,PR.eval,FormFold.step,
    numFreeFold,decode_eq_unpair,previous,List.getD_eq_getElem?_getD]
  by_cases h2 : (unpair n).1≤2
  · by_cases ht : (unpair n).1=2 <;> cases hc:termOccurs x (unpair (unpair n).2).1 <;>
      cases hd:termOccurs x (unpair (unpair n).2).2 <;> simp_all [bit]
  · by_cases h3 : (unpair n).1=3
    · simp_all
    · by_cases h4 : (unpair n).1=4
      · simp_all
      · by_cases h5 : (unpair n).1=5
        · by_cases e:x=(unpair (unpair n).2).1 <;> simp_all [bit]
        · by_cases h6 : (unpair n).1≤6
          · have h : (unpair n).1=6 := by omega
            simp_all [bit]
          · have hne : (unpair n).1≠6:=by omega
            have h2' : ¬(unpair n).1≤2:=h2
            have h6' : ¬(unpair n).1≤6:=h6
            simp [h2',h3,h4,h5,h6',hne,bit]

theorem numFreeLiteralExact (x n : Nat) : test numFreeLiteral x n=bit (numFree x n) := by
  rw [numFreeLiteral,test,runTwo]
  change test (paramCoursePR numFreeStepPR) n x=_
  exact courseExact id bit numFreeStepPR numFreeFold.step numFreeStepExact x n

def safeNumStepPR : PR 3 := lePR tag (constant 2) (constant 1)
  (isTag 3 (andPR (back childL) (back childR))
    (isTag 4 (back body)
      (isTag 5 (eqIf childL parameterL (constant 1)
        (andPR (boolNot (two termOccursLiteral childL parameterR)) (back childR)))
        (isTag 6 (back childR) .zero))))

def safeSetStepPR : PR 3 := lePR tag (constant 2) (constant 1)
  (isTag 3 (andPR (back childL) (back childR))
    (isTag 4 (back body) (isTag 5 (back childR)
      (isTag 6 (eqIf childL parameterL (constant 1)
        (eqIf childL parameterR .zero (back childR))) .zero))))

def safeNumLiteral : PR 2 := two (paramCoursePR safeNumStepPR) (.proj 1) (.proj 0)
def safeSetLiteral : PR 2 := two (paramCoursePR safeSetStepPR) (.proj 1) (.proj 0)

theorem safeNumStepExact (a : Nat×Nat) (n : Nat) (ls : List Bool) :
    step3 safeNumStepPR (pairParameter a) n (pack (ls.map bit))=bit (safeNumFold.step a n ls) := by
  simp [safeNumStepPR,isTag,lePR_exact,andPR_exact,runEq,runConstant,step3,tag,body,childL,childR,runOne,
    runFirst,runSecond,runTwo,termOccursLiteralExact,parameterL,parameterR,pairParameter,boolNot,runChoose,
    back,lookupPrevExact,unpack_pack,PR.eval,FormFold.step,safeNumFold,decode_eq_unpair,
    previous,List.getD_eq_getElem?_getD]
  by_cases h2 : (unpair n).1≤2
  · simp [h2,bit]
  · by_cases h3 : (unpair n).1=3
    · simp_all
    · by_cases h4 : (unpair n).1=4
      · simp_all
      · by_cases h5 : (unpair n).1=5
        · by_cases e:(unpair (unpair n).2).1=a.1 <;> cases hc:termOccurs (unpair (unpair n).2).1 a.2 <;> simp_all [bit]
        · by_cases h6 : (unpair n).1≤6
          · have h : (unpair n).1=6 := by omega
            simp_all [bit]
          · have hne : (unpair n).1≠6:=by omega
            have h2' : ¬(unpair n).1≤2:=h2
            have h6' : ¬(unpair n).1≤6:=h6
            simp [h2',h3,h4,h5,h6',hne,bit]

theorem safeSetStepExact (a : Nat×Nat) (n : Nat) (ls : List Bool) :
    step3 safeSetStepPR (pairParameter a) n (pack (ls.map bit))=bit (safeSetFold.step a n ls) := by
  simp [safeSetStepPR,isTag,lePR_exact,andPR_exact,runEq,runConstant,step3,tag,body,childL,childR,runOne,
    runFirst,runSecond,parameterL,parameterR,pairParameter,
    back,lookupPrevExact,unpack_pack,PR.eval,FormFold.step,safeSetFold,decode_eq_unpair,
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
            by_cases e:(unpair (unpair n).2).1=a.1 <;> by_cases f:(unpair (unpair n).2).1=a.2 <;> simp_all [bit]
          · have hne : (unpair n).1≠6:=by omega
            have h2' : ¬(unpair n).1≤2:=h2
            have h6' : ¬(unpair n).1≤6:=h6
            simp [h2',h3,h4,h5,h6',hne,bit]

theorem safeNumLiteralExact (x t n : Nat) : test safeNumLiteral (pairParameter (x,t)) n=bit (safeNum (x,t) n) := by
  rw [safeNumLiteral,test,runTwo]
  change test (paramCoursePR safeNumStepPR) n (pairParameter (x,t))=_
  exact courseExact pairParameter bit safeNumStepPR safeNumFold.step safeNumStepExact (x,t) n

theorem safeSetLiteralExact (x y n : Nat) : test safeSetLiteral (pairParameter (x,y)) n=bit (safeSet (x,y) n) := by
  rw [safeSetLiteral,test,runTwo]
  change test (paramCoursePR safeSetStepPR) n (pairParameter (x,y))=_
  exact courseExact pairParameter bit safeSetStepPR safeSetFold.step safeSetStepExact (x,y) n

def sub0StepPR : PR 3 := lePR tag (constant 2)
  (Aperture.Code.pair tag (Aperture.Code.pair (two termSubLiteral (.proj 0) childL)
    (isTag 2 childR (two termSubLiteral (.proj 0) childR))))
  (isTag 3 (Aperture.Code.pair (constant 3) (Aperture.Code.pair (back childL) (back childR)))
    (isTag 4 (Aperture.Code.pair (constant 4) (back body))
      (isTag 5 (Aperture.Code.pair tag (Aperture.Code.pair childL (eqIf childL parameterL childR (back childR))))
        (isTag 6 (Aperture.Code.pair tag (Aperture.Code.pair childL (back childR))) .zero))))

def sub1StepPR : PR 3 := lePR tag (constant 2)
  (Aperture.Code.pair tag (Aperture.Code.pair childL (isTag 2 (eqIf childR parameterL parameterR childR) childR)))
  (isTag 3 (Aperture.Code.pair (constant 3) (Aperture.Code.pair (back childL) (back childR)))
    (isTag 4 (Aperture.Code.pair (constant 4) (back body))
      (isTag 5 (Aperture.Code.pair tag (Aperture.Code.pair childL (back childR)))
        (isTag 6 (Aperture.Code.pair tag (Aperture.Code.pair childL (eqIf childL parameterL childR (back childR)))) .zero))))

def sub0Literal : PR 2 := two (paramCoursePR sub0StepPR) (.proj 1) (.proj 0)
def sub1Literal : PR 2 := two (paramCoursePR sub1StepPR) (.proj 1) (.proj 0)

theorem sub0StepExact (a : Nat×Nat) (n : Nat) (ls : List Nat) :
    step3 sub0StepPR (pairParameter a) n (pack (ls.map id))=sub0Fold.step a n ls := by
  simp [sub0StepPR,isTag,lePR_exact,runEq,runConstant,step3,tag,body,childL,childR,runOne,
    runFirst,runSecond,runTwo,termSubLiteralExact,parameterL,pairParameter,
    back,lookupPrevExact,unpack_pack,PR.eval,FormFold.step,sub0Fold,decode_eq_unpair,
    previous,List.getD_eq_getElem?_getD,runPair]
  by_cases h2 : (unpair n).1≤2
  · simp [h2]
  · by_cases h3 : (unpair n).1=3
    · simp_all
    · by_cases h4 : (unpair n).1=4
      · simp_all
      · by_cases h5 : (unpair n).1=5
        · simp_all
        · by_cases h6 : (unpair n).1≤6
          · have h : (unpair n).1=6 := by omega
            simp_all
          · have hne : (unpair n).1≠6:=by omega
            have h2' : ¬(unpair n).1≤2:=h2
            have h6' : ¬(unpair n).1≤6:=h6
            simp [h2',h3,h4,h5,h6',hne]

theorem sub1StepExact (a : Nat×Nat) (n : Nat) (ls : List Nat) :
    step3 sub1StepPR (pairParameter a) n (pack (ls.map id))=sub1Fold.step a n ls := by
  simp [sub1StepPR,isTag,lePR_exact,runEq,runConstant,step3,tag,body,childL,childR,runOne,
    runFirst,runSecond,parameterL,parameterR,pairParameter,
    back,lookupPrevExact,unpack_pack,PR.eval,FormFold.step,sub1Fold,decode_eq_unpair,
    previous,List.getD_eq_getElem?_getD,runPair]
  by_cases h2 : (unpair n).1≤2
  · by_cases ht:(unpair n).1=2 <;> by_cases he:(unpair (unpair n).2).2=a.1 <;> simp [h2,ht,he]
  · by_cases h3 : (unpair n).1=3
    · simp_all
    · by_cases h4 : (unpair n).1=4
      · simp_all
      · by_cases h5 : (unpair n).1=5
        · simp_all
        · by_cases h6 : (unpair n).1≤6
          · have h : (unpair n).1=6 := by omega
            simp_all
          · have hne : (unpair n).1≠6:=by omega
            have h2' : ¬(unpair n).1≤2:=h2
            have h6' : ¬(unpair n).1≤6:=h6
            simp [h2',h3,h4,h5,h6',hne]

theorem sub0LiteralExact (x t n : Nat) : test sub0Literal (pairParameter (x,t)) n=sub0Raw (x,t) n := by
  rw [sub0Literal,test,runTwo]
  change test (paramCoursePR sub0StepPR) n (pairParameter (x,t))=_
  exact courseExact pairParameter id sub0StepPR sub0Fold.step sub0StepExact (x,t) n

theorem sub1LiteralExact (x y n : Nat) : test sub1Literal (pairParameter (x,y)) n=sub1Raw (x,y) n := by
  rw [sub1Literal,test,runTwo]
  change test (paramCoursePR sub1StepPR) n (pairParameter (x,y))=_
  exact courseExact pairParameter id sub1StepPR sub1Fold.step sub1StepExact (x,y) n

#print axioms numFreeLiteralExact
#print axioms safeNumLiteralExact
#print axioms safeSetLiteralExact
#print axioms sub0LiteralExact
#print axioms sub1LiteralExact
#print axioms termOccursLiteralExact
#print axioms termSubLiteralExact
end L2Logic.CodedOmega.Literal
