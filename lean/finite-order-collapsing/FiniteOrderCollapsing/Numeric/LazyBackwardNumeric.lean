import FiniteOrderCollapsing.Numeric.LazyCostCheckNumeric
import FiniteOrderCollapsing.Numeric.LazyFixedInvariant
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.KB Aperture.Batch
open LazyMajorant
open StructuralMajorant (Expr Value Family)

def descOption (d : Option ExprD) := d.elim 0 (fun d => descriptorCode d+1)
def descPR {k : Nat} (tag : Nat) (fields : List (PR k)) := inc (mkPR tag fields)

def backwardAppPR : PR 2 :=
  let s : PR 2 := .proj 0
  let d : PR 2 := .proj 1
  let e := field 1 d
  let env := field 2 d
  let f := two verifyPR (field 1 s) (mkPR 1 [field 1 e,env])
  let x := two verifyPR (field 2 s) (mkPR 1 [field 2 e,env])
  eqIf (field 0 d) (numPR 1) (eqIf (field 0 e) (numPR 2)
    (chooseZero f .zero (chooseZero x .zero (descPR 3 [one pred f,one pred x]))) .zero) .zero

def backwardClosurePR : PR 2 :=
  let d : PR 2 := .proj 1
  let f := field 1 d
  let x := field 2 d
  eqIf (field 0 d) (numPR 3) (chooseZero (field 0 f)
    (descPR 1 [field 1 f,consPR x (field 2 f)]) .zero) .zero

def backwardIteratorPR : PR 2 :=
  let d : PR 2 := .proj 1
  let f := field 1 d
  let x := field 2 d
  eqIf (field 0 d) (numPR 3) (eqIf (field 0 f) (numPR 2)
    (descPR 4 [field 1 f,field 2 f,mkPR 0 [x]]) .zero) .zero

def backwardAccumPR : PR 2 :=
  let s : PR 2 := .proj 0
  let d : PR 2 := .proj 1
  let n := field 1 d
  let f := field 2 d
  let x := field 3 d
  let y := two verifyPR (field 1 s) (mkPR 4 [one pred n,f,x])
  eqIf (field 0 d) (numPR 4) (chooseZero n .zero (chooseZero (field 0 x)
    (chooseZero y .zero (descPR 3 [f,one pred y])) .zero)) .zero

def backwardJoinedPR : PR 2 :=
  let s : PR 2 := field 1 (.proj 0)
  let d : PR 2 := .proj 1
  let f := field 1 d
  let x := field 2 d
  let h := field 1 s
  let i := field 2 s
  let selected := field 4 s
  let arg := field 5 s
  let y := two verifyPR (field 3 s) (mkPR 5 [h,i])
  eqIf (field 0 d) (numPR 3) (eqIf (field 0 f) (numPR 3)
    (eqIf (field 1 f) h (eqIf x arg (eqIf y (inc selected)
      (descPR 3 [selected,arg]) .zero) .zero) .zero) .zero) .zero

def backwardPR : PR 2 :=
  dispatch (field 0 (.proj 0 : PR 2)) 0 [backwardAppPR,backwardClosurePR,backwardIteratorPR,backwardAccumPR,backwardJoinedPR]

theorem proj0Eval {k : Nat} (a : Nat) (xs : Fin k → Nat) : (PR.proj 0).eval (cons a xs)=a := rfl
theorem proj1Eval {k : Nat} (a b : Nat) (xs : Fin k → Nat) : (PR.proj 1).eval (cons a (cons b xs))=b := rfl
theorem zeroEval {k : Nat} (xs : Fin k → Nat) : (PR.zero : PR k).eval xs=0 := rfl
theorem descPRRun {k : Nat} (t : Nat) (l : List (PR k)) (xs : Fin k → Nat) :
    (descPR t l).eval xs = node t (l.map (fun f => f.eval xs))+1 := by
  rw [descPR,runInc,mkPRRun]

theorem backwardAppValid {f x : Expr} {env : List Value} {fv xv : Value} {i j : Nat}
    (hf : verify i (.eval f env)=some fv) (hx : verify j (.eval x env)=some xv) :
    test backwardAppPR (finishCode (.evalApp i j)) (descriptorCode (.eval (.app f x) env)) =
      descOption (some (.invoke fv xv)) := by
  have hf' := (verifyPRParity i (.eval f env)).trans (congrArg valueOptionCode hf)
  have hx' := (verifyPRParity j (.eval x env)).trans (congrArg valueOptionCode hx)
  change test verifyPR i (node 1 [exprCode f,valuesCode env])=valueCode fv+1 at hf'
  change test verifyPR j (node 1 [exprCode x,valuesCode env])=valueCode xv+1 at hx'
  unfold test backwardAppPR
  simp only [runEq,runChoose,runTwo,runOne,runPred,numPRRun,fieldAll,mkPRRun,descPRRun,
    List.map_cons,List.map_nil,proj0Eval,proj1Eval,zeroEval,finishCode,descriptorCode,exprCode,node,unpack_pack,
    List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,ite_true]
  change (if test verifyPR i (node 1 [exprCode f,valuesCode env])=0 then _ else
    if test verifyPR j (node 1 [exprCode x,valuesCode env])=0 then _ else
      node 3 [test verifyPR i (node 1 [exprCode f,valuesCode env])-1,
        test verifyPR j (node 1 [exprCode x,valuesCode env])-1]+1)=_
  rw [hf',hx']
  simp only [Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel]
  rfl

theorem backwardClosureValid (b : Expr) (env : List Value) (x : Value) :
    test backwardClosurePR (finishCode .closure) (descriptorCode (.invoke (.clos b env) x)) =
      descOption (some (.eval b (x::env))) := by
  unfold test backwardClosurePR
  simp [runEq,runChoose,numPRRun,fieldAll,descPRRun,proj1Eval,
    finishCode,descriptorCode,valueCode,node,unpack_pack,consPR,runInc,runPair,descOption,valuesCode]

theorem backwardIteratorValid (n : Nat) (f x : Value) :
    test backwardIteratorPR (finishCode .iterator) (descriptorCode (.invoke (.iter n f) x)) =
      descOption (some (.iter n f (.head x))) := by
  unfold test backwardIteratorPR
  simp [runEq,numPRRun,fieldAll,descPRRun,proj1Eval,
    finishCode,descriptorCode,valueCode,node,unpack_pack,mkPRRun,descOption]

theorem backwardAccumValid {n prior : Nat} {f x y : Value}
    (hp : verify prior (.iter n f (.head x))=some y) :
    test backwardAccumPR (finishCode (.iterAcc prior)) (descriptorCode (.iter (n+1) f (.head x))) =
      descOption (some (.invoke f y)) := by
  have hp' := (verifyPRParity prior (.iter n f (.head x))).trans (congrArg valueOptionCode hp)
  change test verifyPR prior (node 4 [n,valueCode f,node 0 [valueCode x]])=valueCode y+1 at hp'
  unfold test backwardAccumPR
  simp only [runEq,runChoose,runTwo,runOne,runPred,numPRRun,fieldAll,mkPRRun,descPRRun,
    List.map_cons,List.map_nil,proj0Eval,proj1Eval,zeroEval,finishCode,descriptorCode,node,unpack_pack,
    List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,ite_true,Nat.add_sub_cancel,Nat.add_one_ne_zero,ite_false]
  change (if test verifyPR prior (node 4 [n,valueCode f,node 0 [valueCode x]])=0 then 0 else
    node 3 [valueCode f,test verifyPR prior (node 4 [n,valueCode f,node 0 [valueCode x]])-1]+1)=_
  rw [hp']
  simp only [Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel]
  rfl

theorem backwardJoinedValid {r : JoinReturn} (h : r.valid) :
    test backwardJoinedPR (finishCode (.joined r)) (descriptorCode (.invoke (.join r.h) r.arg)) =
      descOption (some (.invoke r.selected r.arg)) := by
  have hp' := (verifyPRParity r.steps (.member r.h r.i)).trans (congrArg valueOptionCode h)
  change test verifyPR r.steps (node 5 [familyCode r.h,r.i])=valueCode r.selected+1 at hp'
  unfold test backwardJoinedPR
  simp only [runEq,runTwo,numPRRun,runInc,fieldAll,mkPRRun,descPRRun,
    List.map_cons,List.map_nil,proj0Eval,proj1Eval,zeroEval,finishCode,joinReturnCode,descriptorCode,valueCode,node,unpack_pack,
    List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,ite_true]
  change (if test verifyPR r.steps (node 5 [familyCode r.h,r.i])=valueCode r.selected+1
    then node 3 [valueCode r.selected,valueCode r.arg]+1 else 0)=_
  rw [hp']
  simp only [ite_true]
  rfl

theorem backwardSelect (s : Finish) (d : ExprD) :
    test backwardPR (finishCode s) (descriptorCode d) =
      test (match s with
      | .evalApp _ _ => backwardAppPR
      | .closure => backwardClosurePR
      | .iterator => backwardIteratorPR
      | .iterAcc _ => backwardAccumPR
      | .joined _ => backwardJoinedPR) (finishCode s) (descriptorCode d) := by
  cases s <;> simp only [test,backwardPR,dispatchRun,fieldAll,proj0Eval,finishCode,node,unpack_pack,
    Nat.zero_le,ite_true,Nat.sub_zero,List.map_cons,List.map_nil,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]

theorem backwardValid {s : Finish} {d e : ExprD} (h : FinishLink s d e) :
    test backwardPR (finishCode s) (descriptorCode e) = descOption (some d) := by
  rw [backwardSelect]
  cases h with
  | app hf hx => exact backwardAppValid hf hx
  | closure => exact backwardClosureValid _ _ _
  | iterator => exact backwardIteratorValid _ _ _
  | accum hp => exact backwardAccumValid hp
  | joined hr => exact backwardJoinedValid hr

def revPR : PR 1 :=
  let p : PR 1 := .proj 0
  one second (two (iterate scanStep) p (pair p .zero))

theorem revParity (p : Word) : unary revPR (pack p)=pack p.reverse := by
  unfold unary revPR
  rw [runOne,runTwo,runPair]
  change unary second (Aperture.Bridge.test (iterate scanStep) (pack p) (encode (pack p) (pack [])))=_
  rw [scanCorrect,runSecond,decoded,List.append_nil,List.take_of_length_le (lengthPackLe p)]

def backwardStepPR : PR 1 :=
  let p := one first (.proj 0)
  let d := one second (.proj 0)
  chooseZero p (.proj 0) (pair (tl p)
    (chooseZero d .zero (two backwardPR (hd p) (one pred d))))

theorem backwardStepEquation (p d : Nat) :
    unary backwardStepPR (encode p d) =
      if p=0 then encode p d
      else encode ((decode (p-1)).2)
        (if d=0 then 0 else test backwardPR ((decode (p-1)).1) (d-1)) := by
  let xs := cons (encode p d) Fin.elim0
  have hp : (one first (.proj 0 : PR 1)).eval xs=p := by
    rw [runOne,runFirst]; change (decode (encode p d)).1=_
    rw [decoded]
  have hd' : (one second (.proj 0 : PR 1)).eval xs=d := by
    rw [runOne,runSecond]; change (decode (encode p d)).2=_
    rw [decoded]
  change backwardStepPR.eval xs = _
  unfold backwardStepPR
  rw [runChoose,hp,runPair,runTl,hp,runChoose,hd',runTwo,runHd,hp,runOne,runPred,hd']
  rfl

inductive BackChain : List Finish → ExprD → ExprD → Prop where
  | nil (d : ExprD) : BackChain [] d d
  | cons {s ss d e f} : FinishLink s e d → BackChain ss e f → BackChain (s::ss) d f

theorem BackChain.append {ss tt : List Finish} {d e f : ExprD}
    (h : BackChain ss d e) (g : BackChain tt e f) : BackChain (ss++tt) d f := by
  induction h with
  | nil => exact g
  | cons h _ ih => exact .cons h (ih g)

theorem reverseChain {ss : List Finish} {d e : ExprD} (h : FinishChain ss d e) :
    BackChain ss.reverse e d := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih =>
    rw [List.reverse_cons]
    exact ih.append (.cons h (.nil _))

theorem postLengthLe (ss : List Finish) : ss.length≤postCode ss := by
  unfold postCode
  simpa using lengthPackLe (ss.map finishCode)

theorem backwardLoop {ss : List Finish} {d e : ExprD} (h : BackChain ss d e)
    (n : Nat) (hn : ss.length≤n) :
    loop (unary backwardStepPR) n (encode (postCode ss) (descOption (some d))) =
      encode 0 (descOption (some e)) := by
  induction h generalizing n with
  | nil =>
    exact frozen (by simp [backwardStepEquation,postCode]) n
  | cons h _ ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [loopStep,backwardStepEquation]
      -- use equation on the first link, leaving the rest suspended
      simp only [postCode,List.map_cons,packedPositive,ite_false,packedHead,packedTail]
      simp only [descOption,Option.elim, Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel]
      rw [backwardValid h]
      exact ih n (by simp at hn; omega)

def backwardChainPR : PR 2 :=
  let p : PR 2 := .proj 0
  let d : PR 2 := .proj 1
  one second (two (iterate backwardStepPR) p (pair (one revPR p) (inc d)))

theorem backwardChainValid {ss : List Finish} {d e : ExprD} (h : FinishChain ss d e) :
    test backwardChainPR (postCode ss) (descriptorCode e)=descOption (some d) := by
  unfold test backwardChainPR
  rw [runOne,runTwo,runPair,runOne,runInc]
  change unary second (Aperture.Bridge.test (iterate backwardStepPR) (postCode ss)
    (encode (unary revPR (postCode ss)) (descOption (some e))))=_
  have hr : unary revPR (postCode ss)=postCode ss.reverse := by
    simp [postCode,revParity,List.map_reverse]
  rw [hr,runIterate,backwardLoop (reverseChain h) _ (by simpa using postLengthLe ss),runSecond,decoded]

#print axioms backwardChainValid
#print axioms backwardValid
end FiniteTrace.LazyNumeric

