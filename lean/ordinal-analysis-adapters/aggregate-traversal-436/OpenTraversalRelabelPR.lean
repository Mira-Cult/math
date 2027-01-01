import OpenTraversalAtomPR

/-! Literal PR renaming of the actual open address tree along any
finite input map. The map is a packed finite word of natural indices;
on indices outside it the lookup returns zero. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis
open NativeLongAsk.ReceiptProofPlan.Numeric
open TraversalPositionHost TraversalPosition TraversalPathHost TraversalPath
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB Aperture.MarkerAddress

def tupleLookup : PR 2 := hd (two (iterate tails) (.proj 0) (.proj 1))

theorem tupleLookupExact (i : Nat) (w : List Nat) :
    test tupleLookup i (pack w)=(w[i]?).getD 0 := by
  unfold test tupleLookup
  rw [runHd,runTwo]
  change (decode (test (iterate tails) i (pack w)-1)).1=_
  rw [dropCode,headPack]
  have h (w : List Nat) : w.headD 0=(w[0]?).getD 0 := by cases w <;> rfl
  rw [h]
  simp [List.getElem?_drop]

def relabelStep : PR 2 :=
  let a:=one first (.proj 0:PR 2)
  let w:=one second (.proj 0:PR 2)
  let t:=addrTag a
  let x:=addrChild₀ a
  let y:=addrChild₁ a
  let v:=addrPayload a
  let rx:=atomPrev x w
  let ry:=atomPrev y w
  let rv:=atomPrev v w
  let make:=fun (tag arg : PR 2)=>inc (pair tag arg)
  let pos:=two tupleLookup (one halfPR x) w
  chooseZero a .zero
    (eqIf t .zero (make t rv)
      (eqIf t (constant 1) (make t rv)
        (eqIf t (constant 2) (make t (pair rx ry))
          (eqIf t (constant 3) a
            (eqIf t (constant 4) (make t (pair rx ry))
              (eqIf t (constant 5)
                (eqIf (one parityPR x) .zero (make t (pair (add pos pos) y))
                  (make t (pair x ry)))
                .zero))))))

def relabelAddressPR : PR 2 := one (coursePR relabelStep) (pair (.proj 0) (.proj 1))

def relabelStepResult (prev : Nat→Nat→Nat) (a w : Nat) : Nat :=
  if a=0 then 0 else
  let p:=decode (a-1)
  let q:=decode p.2
  let make:=fun t u=>encode t u+1
  if p.1=0 then make p.1 (prev p.2 w) else
  if p.1=1 then make p.1 (prev p.2 w) else
  if p.1=2 then make p.1 (encode (prev q.1 w) (prev q.2 w)) else
  if p.1=3 then a else
  if p.1=4 then make p.1 (encode (prev q.1 w) (prev q.2 w)) else
  if p.1=5 then
    if q.1%2=0 then make p.1 (encode (2*test tupleLookup (q.1/2) w) q.2)
    else make p.1 (encode q.1 (prev q.2 w))
  else 0

theorem relabelStepExact (time state : Nat) :
    test relabelStep time state=relabelStepResult (prevResult time state) (decode time).1 (decode time).2 := by
  unfold test relabelStep relabelStepResult atomPrev addrTag addrPayload addrChild₀ addrChild₁ prevResult
  simp only [runChoose,runEq,runConstant,runOne,runFirst,runSecond,runPred,proj0Host,proj1Host,lookupPrevExact,runPair,
    halfPR_correct,parityPR_correct,addrPayload,runInc,runTwo,runAdd]
  simp only [runOne,runSecond,runFirst,runPred,proj0Host,proj1Host,PR.eval,Nat.two_mul]
  rfl

theorem relabelStepCorrect (a : Address) (w : List Nat) (prev : Nat→Nat→Nat)
    (h : ∀ b : Address,b.code<a.code→prev b.code (pack w)=(relabel (fun i=>(w[i]?).getD 0) b).code) :
    relabelStepResult prev a.code (pack w)=(relabel (fun i=>(w[i]?).getD 0) a).code := by
  cases a <;> simp [relabelStepResult,Address.code,decoded,relabel]
  case left a=>rw [h a (addrCodeChildLeft a)]
  case right a=>rw [h a (addrCodeChildRight a)]
  case product a b=>rw [h a (addrCodeChildProd a b).1,h b (addrCodeChildProd a b).2]
  case expCons a b=>rw [h a (addrCodeChildExp a b).1,h b (addrCodeChildExp a b).2]
  case indexed i a=>
    rw [h a (addrCodeChildIndexed i a),tupleLookupExact]
    by_cases hp:i%2=0 <;> simp [hp,Address.code]

theorem relabelCourseCorrect (n : Nat) :
    ∀ a : Address,∀ w : List Nat,encode a.code (pack w)=n→
      test relabelStep n (pack (valueTable relabelStep n))=(relabel (fun i=>(w[i]?).getD 0) a).code := by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    intro a w e
    rw [relabelStepExact,←e,decoded]
    apply relabelStepCorrect
    intro b hb
    have lt : encode b.code (pack w)<encode a.code (pack w) := by
      unfold encode
      have ht:=triMono (b.code+pack w+1) (a.code+pack w) (by omega)
      rw [tri] at ht
      omega
    rw [e] at lt
    unfold prevResult
    rw [e,unpack_pack,valueTableLookup _ _ _ lt]
    exact ih _ lt b w rfl

theorem relabelAddressPRExact (a : Address) (w : List Nat) :
    test relabelAddressPR a.code (pack w)=(relabel (fun i=>(w[i]?).getD 0) a).code := by
  unfold relabelAddressPR test
  rw [runOne,runPair]
  change unary (coursePR relabelStep) (encode a.code (pack w))=_
  rw [coursePRExact]
  exact relabelCourseCorrect _ a w rfl

#print axioms relabelAddressPRExact
end NativeLongAsk.OrderSemantic.OpenAggregate
