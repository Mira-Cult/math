import OpenTraversalFlatOrder
import OrdinalAnalysisAdaptersAggregate436.OpenAggregateCodec

/-! Primitive recursive finite support, independent of the evaluator and
actual traversal receipt. On malformed coordinates the recursion still
terminates; exactness is proved on every literal Address tree. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis
open NativeLongAsk.ReceiptProofPlan.Numeric
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB Aperture.MarkerAddress
open TraversalPositionHost TraversalPosition TraversalPathHost TraversalPath

def atomPrev (a i : PR 2) : PR 2 :=
  lookupPrev (.proj 1) (.proj 0) (pair a i)

def atomStep : PR 2 :=
  let a:=one first (.proj 0:PR 2)
  let i:=one second (.proj 0:PR 2)
  let t:=addrTag a
  let x:=addrChild₀ a
  let y:=addrChild₁ a
  let v:=addrPayload a
  let both:=eqIf (atomPrev x i) (constant 1) (constant 1) (atomPrev y i)
  chooseZero a .zero
    (eqIf t (constant 0) (atomPrev v i)
      (eqIf t (constant 1) (atomPrev v i)
        (eqIf t (constant 2) both
          (eqIf t (constant 4) both
            (eqIf t (constant 5)
              (eqIf (one parityPR x) .zero (eqIf (one halfPR x) i (constant 1) .zero) (atomPrev y i))
              .zero)))))

def atomsMemberPR : PR 2 := one (coursePR atomStep) (pair (.proj 0) (.proj 1))

def atomStepResult (prev : Nat→Nat→Nat) (a i : Nat) : Nat :=
  if a=0 then 0 else
  let p:=decode (a-1)
  let q:=decode p.2
  let both:=if prev q.1 i=1 then 1 else prev q.2 i
  if p.1=0 then prev p.2 i else
  if p.1=1 then prev p.2 i else
  if p.1=2 then both else
  if p.1=4 then both else
  if p.1=5 then if q.1%2=0 then if q.1/2=i then 1 else 0 else prev q.2 i else 0

set_option maxHeartbeats 100000 in
theorem atomStepExact (time state : Nat) :
    test atomStep time state=atomStepResult (prevResult time state) (decode time).1 (decode time).2 := by
  unfold test atomStep atomStepResult atomPrev addrTag addrPayload addrChild₀ addrChild₁ prevResult
  simp only [runChoose,runEq,runConstant,runOne,runFirst,runSecond,runPred,proj0Host,proj1Host,lookupPrevExact,runPair,
    halfPR_correct,parityPR_correct,addrPayload]
  simp only [runOne,runSecond,runFirst,runPred,proj0Host,proj1Host,PR.eval]
  rfl

theorem atomStepCorrect (a : Address) (i : Nat) (prev : Nat→Nat→Nat)
    (h : ∀ b : Address,b.code<a.code→prev b.code i=if i∈atoms b then 1 else 0) :
    atomStepResult prev a.code i=if i∈atoms a then 1 else 0 := by
  cases a <;> simp [atomStepResult,Address.code,decoded,atoms]
  case left a=>exact h a (addrCodeChildLeft a)
  case right a=>exact h a (addrCodeChildRight a)
  case product a b=>
    rw [h a (addrCodeChildProd a b).1,h b (addrCodeChildProd a b).2]
    by_cases ha:i∈atoms a <;> by_cases hb:i∈atoms b <;> simp [ha,hb]
  case expCons a b=>
    rw [h a (addrCodeChildExp a b).1,h b (addrCodeChildExp a b).2]
    by_cases ha:i∈atoms a <;> by_cases hb:i∈atoms b <;> simp [ha,hb]
  case indexed n a=>
    rw [h a (addrCodeChildIndexed n a)]
    by_cases hp:n%2=0 <;> by_cases hi:i=n/2 <;> simp [hp,hi,eq_comm]

theorem atomCourseCorrect (n : Nat) :
    ∀ a : Address,∀ i : Nat,encode a.code i=n→
      test atomStep n (pack (valueTable atomStep n))=if i∈atoms a then 1 else 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    intro a i e
    rw [atomStepExact,←e,decoded]
    apply atomStepCorrect
    intro b hb
    have lt : encode b.code i < encode a.code i := by
      unfold encode
      have ht:=triMono (b.code+i+1) (a.code+i) (by omega)
      rw [tri] at ht
      omega
    rw [e] at lt
    unfold prevResult
    rw [e,unpack_pack,valueTableLookup _ _ _ lt]
    exact ih _ lt b i rfl

theorem atomsMemberPRExact (a : Address) (i : Nat) :
    test atomsMemberPR a.code i=if i∈atoms a then 1 else 0 := by
  unfold atomsMemberPR test
  rw [runOne,runPair]
  change unary (coursePR atomStep) (encode a.code i)=_
  rw [coursePRExact]
  exact atomCourseCorrect _ a i rfl

def atomMissingPR : PR 2 :=
  eqIf (two atomsMemberPR (.proj 1) (.proj 0)) (constant 1) .zero (constant 1)

def fullSupportPR : PR 2 := eqIf (two (earlierAccept atomMissingPR) (.proj 0) (.proj 1)) .zero (constant 1) .zero

theorem fullSupportPRExact (k : Nat) (a : Address) :
    test fullSupportPR k a.code=1 ↔ fullCheck k a=true := by
  unfold fullSupportPR test
  rw [runEq,runTwo,runConstant,earlierAcceptExact]
  change (if (if ∃ i<k,test atomMissingPR i a.code=1 then 1 else 0)=0 then 1 else 0)=1 ↔ fullCheck k a=true
  rw [fullCheckExact]
  have e (i : Nat) : test atomMissingPR i a.code=1 ↔ i∉atoms a := by
    unfold atomMissingPR test
    rw [runEq,runTwo,runConstant]
    change (if test atomsMemberPR a.code i=1 then 0 else 1)=1 ↔ i∉atoms a
    rw [atomsMemberPRExact]
    by_cases h:i∈atoms a <;> simp [h]
  simp only [e]
  by_cases h : ∃ i<k,i∉atoms a <;> simp_all

#print axioms atomsMemberPRExact
#print axioms fullSupportPRExact
end NativeLongAsk.OrderSemantic.OpenAggregate
