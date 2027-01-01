import ClosedOpenAddress
import OpenTraversalRelabelPR
import OpenAggregateFixedCut

/-! The literal finite address recoding and zero-child BH label endpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis
open NativeLongAsk.ReceiptProofPlan.Numeric
open TraversalPositionHost TraversalPosition TraversalPathHost TraversalPath
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB Aperture.MarkerAddress

def oddShiftStep : PR 2 :=
  let a:=one first (.proj 0:PR 2)
  let t:=addrTag a
  let x:=addrChild₀ a
  let y:=addrChild₁ a
  let v:=addrPayload a
  let rx:=atomPrev x .zero
  let ry:=atomPrev y .zero
  let rv:=atomPrev v .zero
  let make:=fun (tag arg : PR 2)=>inc (pair tag arg)
  chooseZero a .zero
    (eqIf t .zero (make t rv)
      (eqIf t (constant 1) (make t rv)
        (eqIf t (constant 2) (make t (pair rx ry))
          (eqIf t (constant 3) a
            (eqIf t (constant 4) (make t (pair rx ry))
              (eqIf t (constant 5) (make t (pair (inc (add x x)) ry)) .zero))))))

def oddShiftPR : PR 1 := one (coursePR oddShiftStep) (pair (.proj 0) .zero)

def oddShiftStepResult (prev : Nat→Nat→Nat) (a : Nat) : Nat :=
  if a=0 then 0 else
  let p:=decode (a-1)
  let q:=decode p.2
  let make:=fun t u=>encode t u+1
  if p.1=0 then make p.1 (prev p.2 0) else
  if p.1=1 then make p.1 (prev p.2 0) else
  if p.1=2 then make p.1 (encode (prev q.1 0) (prev q.2 0)) else
  if p.1=3 then a else
  if p.1=4 then make p.1 (encode (prev q.1 0) (prev q.2 0)) else
  if p.1=5 then make p.1 (encode (2*q.1+1) (prev q.2 0)) else 0

theorem oddShiftStepExact (time state : Nat) :
    test oddShiftStep time state=oddShiftStepResult (prevResult time state) (decode time).1 := by
  unfold test oddShiftStep oddShiftStepResult atomPrev addrTag addrPayload addrChild₀ addrChild₁ prevResult
  simp only [runChoose,runEq,runConstant,runOne,runFirst,runSecond,runPred,proj0Host,proj1Host,lookupPrevExact,runPair,addrPayload,runInc,runTwo,runAdd]
  simp only [runOne,runSecond,runFirst,runPred,proj0Host,proj1Host,PR.eval,Nat.two_mul]
  rfl

theorem oddShiftStepCorrect (a : Address) (prev : Nat→Nat→Nat)
    (h : ∀ b : Address,b.code<a.code→prev b.code 0=(oddShift b).code) :
    oddShiftStepResult prev a.code=(oddShift a).code := by
  cases a <;> simp [oddShiftStepResult,Address.code,decoded,oddShift]
  case left a=>rw [h a (addrCodeChildLeft a)]
  case right a=>rw [h a (addrCodeChildRight a)]
  case product a b=>rw [h a (addrCodeChildProd a b).1,h b (addrCodeChildProd a b).2]
  case expCons a b=>rw [h a (addrCodeChildExp a b).1,h b (addrCodeChildExp a b).2]
  case indexed i a=>rw [h a (addrCodeChildIndexed i a)]

theorem oddShiftCourseCorrect (n : Nat) :
    ∀ a : Address,encode a.code 0=n→
      test oddShiftStep n (pack (valueTable oddShiftStep n))=(oddShift a).code := by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    intro a e
    rw [oddShiftStepExact,←e,decoded]
    apply oddShiftStepCorrect
    intro b hb
    have lt : encode b.code 0<encode a.code 0 := by
      unfold encode
      simp only [Nat.add_zero]
      have ht:=triMono (b.code+1) a.code (by omega)
      rw [tri] at ht
      omega
    rw [e] at lt
    unfold prevResult
    rw [e,unpack_pack,valueTableLookup _ _ _ lt]
    exact ih _ lt b rfl

theorem oddShiftPRExact (a : Address) : unary oddShiftPR a.code=(oddShift a).code := by
  unfold oddShiftPR unary
  rw [runOne,runPair]
  change unary (coursePR oddShiftStep) (encode a.code 0)=_
  rw [coursePRExact]
  exact oddShiftCourseCorrect _ a rfl

def stageAddress (b : Nat) (a : Address) := Address.right (.indexed (2*b+1) (.left a))

theorem stageAddressBefore (b : Nat) (a c : Address) :
    Address.before (stageAddress b a) (stageAddress b c)=Address.before a c := by
  simp [stageAddress,Address.before]

theorem stageAddressAtoms {b : Nat} {a : Address} (h : atoms a=[]) : atoms (stageAddress b a)=[] := by
  unfold stageAddress
  simp [atoms,h]

theorem noAtomsRelabel {a : Address} (h : atoms a=[]) (p : Nat→Nat) : relabel p a=a := by
  induction a with
  | unit=>rfl
  | expNil=>rfl
  | left a ih=>exact congrArg Address.left (ih h)
  | right a ih=>exact congrArg Address.right (ih h)
  | product a b ih1 ih2=>simp [atoms] at h; simp [relabel,ih1 h.1,ih2 h.2]
  | expCons a b ih1 ih2=>simp [atoms] at h; simp [relabel,ih1 h.1,ih2 h.2]
  | indexed i a ih=>
    by_cases e:i%2=0
    · simp [atoms,e] at h
    · simp [atoms,e] at h
      simp [relabel,e,ih h]

theorem emptyStageLabel {g b : Nat} {a : Address} (h : StageAdmits g b 0 a) (hs : atoms a=[]) :
    ∃ r,unary (flatLabelPR g b) (labelCode 0 (stageAddress b a) r)=1 := by
  apply flatLabelCanonExists
  · exact .body b (Nat.le_refl b) h
  · simp [fullCheck,stageAddressAtoms hs]

def zeroNode (b : Nat) (a : Address) (r : Nat) := indexedNodeCode (labelCode 0 (stageAddress b a) r) []

theorem zeroNodeLegal {g b : Nat} {a : Address} {r : Nat}
    (h : unary (flatLabelPR g b) (labelCode 0 (stageAddress b a) r)=1) : numericLegal g b (zeroNode b a r) := by
  apply (numericLegalNodeExact _ _ _ _).mpr
  simp [show unary (flatLabelPR g b) (encode 0 (encode (stageAddress b a).code r))=1 from h,labelArity,labelCode,decoded]

theorem zeroNodeCompare (b : Nat) (a c : Address) (r s : Nat) (ha : atoms a=[]) (hc : atoms c=[]) :
    numericLess (zeroNode b a r) (zeroNode b c s)↔Address.before a c=true := by
  unfold zeroNode
  rw [bhCompareRuleExact]
  unfold BHRule
  simp only [List.length_nil,List.range_zero,List.map_nil,List.not_mem_nil,implies_true,
    and_true,exists_false,false_and,or_false]
  rw [flatLabelPairExact, noAtomsRelabel (stageAddressAtoms ha),noAtomsRelabel (stageAddressAtoms hc),stageAddressBefore]
  simp

#print axioms oddShiftPRExact
#print axioms zeroNodeCompare
end NativeLongAsk.OrderSemantic.OpenAggregate
