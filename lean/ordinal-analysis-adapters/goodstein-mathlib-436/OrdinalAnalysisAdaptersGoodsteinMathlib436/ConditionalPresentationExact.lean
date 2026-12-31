import OrdinalAnalysisExamples.ConditionalTagged
import PRALogic.ModelAutomation.ConditionalTaggedModel

/-! The literal programs used in source proofs agree, on every raw
standard numerical code, with the original conditional tagged orders
of the methodology article. These equations do not replace the
separate arbitrary-model derivations. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.Packed.ConditionalOrder
open Aperture.Bridge Aperture.Code
open OrdinalProperties.ConditionalTail

def acceptedBool (p : PR 1) (n : Nat) : Bool := decide (unary p n=1)
def binaryBool (p : PR 2) (n m : Nat) : Bool := decide (test p n m=1)

theorem seenCodeExact (p : PR 1) (n : Nat) :
    unary (seenProgram p) n = if seen (acceptedBool p) n then 1 else 0 := by
  unfold seenProgram unary
  rw [runTwo,runInc]
  change test (earlierAccept (liftCheck p)) (n+1) 0 = _
  rw [earlierAcceptExact]
  have e : (∃ k<n+1,test (liftCheck p) k 0=1) ↔ seen (acceptedBool p) n=true := by
    rw [seenIff]
    constructor
    · rintro ⟨k,hk,h⟩
      refine ⟨k,by omega,?_⟩
      unfold liftCheck test at h
      rw [runOne] at h
      change unary p k=1 at h
      simpa [acceptedBool] using h
    · rintro ⟨k,hk,h⟩
      refine ⟨k,by omega,?_⟩
      unfold liftCheck test
      rw [runOne]
      change unary p k=1
      simpa [acceptedBool] using h
  by_cases h : seen (acceptedBool p) n=true
  · rw [ite_eq_left (e.mpr h),ite_eq_left h]
  · have no : ¬ (∃ k<n+1,test (liftCheck p) k 0=1) := fun q=>h (e.mp q)
    rw [ite_eq_right no,ite_eq_right h]

theorem lessCodeExact (p : PR 1) (x y : Nat) :
    test (lessProgram p) x y = 1 ↔ conditionalTest (acceptedBool p) x y=true := by
  have lt (a b : Nat) : LTh a b ↔ a<b := by
    unfold LTh LEq subM
    change test minus b (a+1)=0 ↔ a<b
    rw [runMinus]
    -- LTh uses subtraction of b from successor a.
    omega
  have e := lessExact (M:=Nat) p x y
  change (test (lessProgram p) x y=1 ↔
    (LTh x y ∧ unary (seenProgram p) x=0) ∨
    (LTh y x ∧ unary (seenProgram p) y=1)) at e
  rw [e,testExact,lt,lt,seenCodeExact,seenCodeExact]
  unfold conditionalLess
  cases hx : seen (acceptedBool p) x <;> cases hy : seen (acceptedBool p) y <;> simp

theorem parityCodeExact (n : Nat) : unary parityProgram n=n%2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (chooseZero (.proj 0) (constant 1) .zero : PR 2).eval
      (cons (unary parityProgram n) (cons n Fin.elim0)) = _
    rw [runChoose,runConstant]
    change (if unary parityProgram n=0 then 1 else 0)=(n+1)%2
    rw [ih]
    split <;> omega

theorem halfCodeExact (n : Nat) : unary halfProgram n=n/2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (chooseZero (one parityProgram (.proj 1)) (.proj 0) (inc (.proj 0)) : PR 2).eval
      (cons (unary halfProgram n) (cons n Fin.elim0))=_
    rw [runChoose,runOne,runInc]
    change (if unary parityProgram n=0 then unary halfProgram n else unary halfProgram n+1)=(n+1)/2
    rw [parityCodeExact,ih]
    split <;> omega

theorem tagDomainCodeExact (dom : PR 1) (x : Nat) :
    unary (tagDomain dom) x=1 ↔ taggedValid (acceptedBool dom) x=true := by
  unfold tagDomain unary
  rw [runChoose,runConstant,runOne]
  change (if unary parityProgram x=0 then 1 else unary dom (unary halfProgram x))=1 ↔ _
  rw [parityCodeExact,halfCodeExact]
  unfold taggedValid acceptedBool
  by_cases h:x%2=0 <;> simp [h]

theorem tagLessCodeExact (l r : PR 2) (x y : Nat) :
    test (tagLess l r) x y=1 ↔ taggedTest (binaryBool l) (binaryBool r) x y=true := by
  unfold tagLess test
  rw [runChoose,runOne,runChoose,runOne,runTwo,runOne,runOne,runConstant,
    runChoose,runOne,runTwo,runOne,runOne]
  change (if unary parityProgram x=0 then
      if unary parityProgram y=0 then test l (unary halfProgram x) (unary halfProgram y) else 1
    else if unary parityProgram y=0 then 0 else test r (unary halfProgram x) (unary halfProgram y))=1 ↔ _
  rw [parityCodeExact,parityCodeExact,halfCodeExact,halfCodeExact]
  unfold taggedTest binaryBool
  by_cases hx:x%2=0 <;> by_cases hy:y%2=0 <;> simp [hx,hy]

theorem taggedConditionalExact (p : PR 1) (r : PR 2) (x y : Nat) :
    test (tagLess (lessProgram p) r) x y=1 ↔
      taggedTest (conditionalTest (acceptedBool p)) (binaryBool r) x y=true := by
  have e : binaryBool (lessProgram p)=conditionalTest (acceptedBool p) := by
    funext x y
    apply Bool.eq_iff_iff.mpr
    simpa [binaryBool] using lessCodeExact p x y
  rw [tagLessCodeExact,e]

theorem tagRightCutCodeExact (p dom : PR 1) (r : PR 2) (x a : Nat) :
    test (tagRightCut dom (lessProgram p) r) x a=1 ↔
      taggedValid (acceptedBool dom) x=true ∧
      taggedTest (conditionalTest (acceptedBool p)) (binaryBool r) x (2*a+1)=true := by
  unfold tagRightCut test
  rw [runEq,runOne,runConstant,runTwo,runInc,runOne]
  change (if unary (tagDomain dom) x=1 then
    test (tagLess (lessProgram p) r) x (unary doubleProgram a+1) else 0)=1 ↔ _
  have double : unary doubleProgram a=2*a := by
    unfold unary doubleProgram; rw [runAdd]; change a+a=2*a;omega
  rw [double]
  split
  · rename_i h
    rw [taggedConditionalExact,(tagDomainCodeExact dom x).mp h]
    simp
  · rename_i h
    have no : ¬taggedValid (acceptedBool dom) x=true := fun e=>h ((tagDomainCodeExact dom x).mpr e)
    simp [no]

theorem tagLeftCutCodeExact (p dom : PR 1) (r : PR 2) (x a : Nat) :
    test (tagLeftCut dom (lessProgram p) r) x a=1 ↔
      taggedValid (acceptedBool dom) x=true ∧
      taggedTest (conditionalTest (acceptedBool p)) (binaryBool r) x (2*a)=true := by
  unfold tagLeftCut test
  rw [runEq,runOne,runConstant,runTwo,runOne]
  change (if unary (tagDomain dom) x=1 then
    test (tagLess (lessProgram p) r) x (unary doubleProgram a) else 0)=1 ↔ _
  have double : unary doubleProgram a=2*a := by
    unfold unary doubleProgram; rw [runAdd]; change a+a=2*a;omega
  rw [double]
  split
  · rename_i h
    rw [taggedConditionalExact,(tagDomainCodeExact dom x).mp h]
    simp
  · rename_i h
    have no : ¬taggedValid (acceptedBool dom) x=true := fun e=>h ((tagDomainCodeExact dom x).mpr e)
    simp [no]

theorem finiteCutCodeExact (p dom : PR 1) (r : PR 2) (x a : Nat)
    (no : unary (seenProgram p) a=0) :
    test (tagLeftCut dom (lessProgram p) r) x a=1 ↔ x<2*a ∧ x%2=0 := by
  have h : seen (acceptedBool p) a=false := by
    rw [seenCodeExact] at no
    cases e:seen (acceptedBool p) a <;> simp_all
  rw [tagLeftCutCodeExact,finiteCut _ _ _ _ h]
  constructor
  · exact And.right
  · rintro ⟨lt,ev⟩
    exact ⟨by simp [taggedValid,ev],lt,ev⟩

#print axioms finiteCutCodeExact
#print axioms taggedConditionalExact
#print axioms tagRightCutCodeExact
end Aperture.PRA.Packed.ConditionalOrder
