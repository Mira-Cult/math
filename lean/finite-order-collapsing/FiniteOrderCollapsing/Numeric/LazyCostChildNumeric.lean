import FiniteOrderCollapsing.Numeric.LazyMarkerNumeric
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.KB Aperture.Batch
open LazyMajorant
open StructuralMajorant (Expr Value Family)

def doublePR {k : Nat} (x : PR k) := add x x
def halfPR : PR 1 := .recN .zero (eqIf (.proj 1) (inc (doublePR (.proj 0))) (inc (.proj 0)) (.proj 0))
theorem halfParity (n : Nat) : unary halfPR n=n/2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (eqIf (.proj 1) (inc (doublePR (.proj 0))) (inc (.proj 0)) (.proj 0) : PR 2).eval
      (cons (unary halfPR n) (cons n Fin.elim0)) = _
    rw [runEq,runInc,ih]
    simp [doublePR,runAdd,runInc,PR.eval,cons]
    change (if n = n/2 + n/2 + 1 then n/2 + 1 else n/2) = (n+1)/2
    split <;> omega

def modTwoPR {k : Nat} (i : PR k) := sub i (doublePR (one halfPR i))
theorem modTwoRun {k : Nat} (i : PR k) (xs : Fin k → Nat) :
    (modTwoPR i).eval xs=i.eval xs%2 := by
  simp [modTwoPR,doublePR,runSub,runAdd,runOne,halfParity]
  omega

def costCode : CostD → Nat
  | .one => node 0 []
  | .root e => node 1 [exprCode e]
  | .eval e env => node 2 [exprCode e,valuesCode env]
  | .call f x => node 3 [descriptorCode f,descriptorCode x]
  | .family h x => node 4 [familyCode h,valueCode x]
def costOption (c : Option CostD) := c.elim 0 (fun c => costCode c+1)

def oneCostPR {k : Nat} : PR k := inc (mkPR 0 [])
def evalCostPR {k : Nat} (e env : PR k) := inc (mkPR 2 [e,env])
def callCostPR {k : Nat} (f x : PR k) := inc (mkPR 3 [f,x])
def familyCostPR {k : Nat} (h x : PR k) := inc (mkPR 4 [h,x])

def iteratorChildPR : PR 4 :=
  let n : PR 4 := .proj 0
  let f : PR 4 := .proj 1
  let x : PR 4 := .proj 2
  let i : PR 4 := .proj 3
  ltIf i (inc (inc (doublePR n)))
    (eqIf i (inc (doublePR n)) oneCostPR
      (chooseZero (modTwoPR i) oneCostPR
        (callCostPR (mkPR 0 [f]) (mkPR 4 [sub n (one halfPR (inc i)),f,mkPR 0 [x]]))))
    .zero

theorem iteratorChildParity (n : Nat) (f x : Value) (i : Nat) :
    iteratorChildPR.eval (cons n (cons (valueCode f) (cons (valueCode x) (cons i Fin.elim0)))) =
      costOption (iteratorChild n f x i) := by
  unfold iteratorChildPR iteratorChild
  simp only [runLt,runEq,runChoose,modTwoRun,runInc,runAdd,doublePR,runSub,runOne,halfParity,
    mkPRRun,oneCostPR,callCostPR,List.map_cons,List.map_nil,PR.eval,cons,Fin.cases_zero]
  change (if i<n+n+2 then if i=n+n+1 then node 0 []+1
    else if i%2=0 then node 0 []+1
    else node 3 [node 0 [valueCode f],node 4 [n-(i+1)/2,valueCode f,node 0 [valueCode x]]]+1
    else 0)=_
  have h2 : n+n=2*n := by omega
  rw [h2]
  by_cases h : i<2*n+2
  · by_cases he : i=2*n+1
    · simp [he,costOption,costCode]
    · by_cases hm : i%2=0
      · simp [h,he,hm,costOption,costCode]
      · have hi : i≠0 := by omega
        simp [h,he,hm,hi,costOption,costCode,descriptorCode]
  · simp [h,costOption]

def four {k : Nat} (f : PR 4) (a b c d : PR k) : PR k :=
  .comp f (Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d))))
theorem runFour {k : Nat} (f : PR 4) (a b c d : PR k) (xs : Fin k → Nat) :
    (four f a b c d).eval xs = f.eval (cons (a.eval xs) (cons (b.eval xs) (cons (c.eval xs) (cons (d.eval xs) Fin.elim0)))) := by
  unfold four
  rw [PR.eval]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.cases rfl (fun m => Fin.elim0 m) l) k) j) i

def callChildPR : PR 3 :=
  let f : PR 3 := .proj 0
  let x : PR 3 := .proj 1
  let i : PR 3 := .proj 2
  dispatch (field 0 f) 0 [
    dispatch i 0 [evalCostPR (field 1 f) (consPR x (field 2 f)),oneCostPR],
    .zero,
    four iteratorChildPR (field 1 f) (field 2 f) x i,
    dispatch i 0 [familyCostPR (field 1 f) x,oneCostPR]]

theorem valListPack (env : List Value) : valuesCode env = pack (env.map valueCode) := by
  induction env with
  | nil => simp [valuesCode]
  | cons a env ih => simp [valuesCode,ih,pack]

theorem callChildParity (f x : Value) (i : Nat) :
    callChildPR.eval (cons (valueCode f) (cons (valueCode x) (cons i Fin.elim0))) =
      costOption (callChild f x i) := by
  cases f with
  | iter n f =>
    simp [callChildPR,dispatchRun,fieldAll,valueCode,node,PR.eval,cons,unpack_pack,runFour]
    exact iteratorChildParity n f x i
  | num n =>
    simp [callChildPR,dispatchRun,fieldAll,valueCode,node,PR.eval,cons,unpack_pack,callChild,costOption]
  | clos b env =>
    cases i with
    | zero =>
      simp [callChildPR,dispatchRun,fieldAll,valueCode,node,PR.eval,cons,unpack_pack,callChild,costOption,costCode,
        evalCostPR,runInc,mkPRRun,consPR,runPair,valuesCode]
      rfl
    | succ i =>
      cases i <;> simp [callChildPR,dispatchRun,fieldAll,valueCode,node,PR.eval,cons,unpack_pack,callChild,costOption,costCode,
        oneCostPR,runInc,mkPRRun] <;> rfl
  | join h =>
    cases i with
    | zero =>
      simp [callChildPR,dispatchRun,fieldAll,valueCode,node,PR.eval,cons,unpack_pack,callChild,costOption,costCode,
        familyCostPR,runInc,mkPRRun]
      rfl
    | succ i =>
      cases i <;> simp [callChildPR,dispatchRun,fieldAll,valueCode,node,PR.eval,cons,unpack_pack,callChild,costOption,costCode,
        oneCostPR,runInc,mkPRRun] <;> rfl

def appChildPR : PR 3 :=
  let e : PR 3 := .proj 0
  let env : PR 3 := .proj 1
  let i : PR 3 := .proj 2
  let f := field 1 e
  let x := field 2 e
  eqIf (field 0 e) (numPR 2)
    (dispatch i 0 [callCostPR (mkPR 1 [f,env]) (mkPR 1 [x,env]),oneCostPR,
      evalCostPR x env,oneCostPR,evalCostPR f env,oneCostPR]) .zero

theorem appChildParity (e : Expr) (env : List Value) (i : Nat) :
    appChildPR.eval (cons (exprCode e) (cons (valuesCode env) (cons i Fin.elim0))) =
      costOption (next (.eval e env) i emptyReceipt) := by
  cases e with
  | app f x =>
    rcases i with _|i
    · simp [appChildPR,runEq,numPRRun,dispatchRun,fieldAll,exprCode,node,PR.eval,cons,unpack_pack,next,
        Receipt.empty,callCostPR,runInc,mkPRRun,costOption,costCode,descriptorCode] <;> rfl
    · rcases i with _|i
      · simp [appChildPR,runEq,numPRRun,dispatchRun,fieldAll,exprCode,node,PR.eval,cons,unpack_pack,next,
          Receipt.empty,oneCostPR,runInc,mkPRRun,costOption,costCode] <;> rfl
      · rcases i with _|i
        · simp [appChildPR,runEq,numPRRun,dispatchRun,fieldAll,exprCode,node,PR.eval,cons,unpack_pack,next,
            Receipt.empty,evalCostPR,runInc,mkPRRun,costOption,costCode] <;> rfl
        · rcases i with _|i
          · simp [appChildPR,runEq,numPRRun,dispatchRun,fieldAll,exprCode,node,PR.eval,cons,unpack_pack,next,
              Receipt.empty,oneCostPR,runInc,mkPRRun,costOption,costCode] <;> rfl
          · rcases i with _|i
            · simp [appChildPR,runEq,numPRRun,dispatchRun,fieldAll,exprCode,node,PR.eval,cons,unpack_pack,next,
                Receipt.empty,evalCostPR,runInc,mkPRRun,costOption,costCode] <;> rfl
            · rcases i with _|i
              · simp [appChildPR,runEq,numPRRun,dispatchRun,fieldAll,exprCode,node,PR.eval,cons,unpack_pack,next,
                  Receipt.empty,oneCostPR,runInc,mkPRRun,costOption,costCode] <;> rfl
              · simp [appChildPR,runEq,numPRRun,dispatchRun,fieldAll,exprCode,node,PR.eval,cons,unpack_pack,next,
                  Receipt.empty,costOption] <;> rfl
  | var _ | lam _ | draw =>
    simp [appChildPR,runEq,numPRRun,fieldAll,exprCode,node,PR.eval,cons,unpack_pack,next,Receipt.empty,costOption]

def checkedCallPR : PR 5 :=
  let f : PR 5 := .proj 0
  let x : PR 5 := .proj 1
  let i : PR 5 := .proj 2
  let vf := two verifyPR (.proj 3) f
  let vx := two verifyPR (.proj 4) x
  chooseZero vf .zero (chooseZero vx .zero (three callChildPR (one pred vf) (one pred vx) i))

theorem checkedCallParity (f x : ExprD) (i : Nat) (r : Receipt) :
    checkedCallPR.eval (cons (descriptorCode f) (cons (descriptorCode x) (cons i (cons r.left (cons r.right Fin.elim0))))) =
      costOption (next (.call f x) i r) := by
  simp only [checkedCallPR,runChoose,runTwo,runThree,runOne,runPred,PR.eval,cons]
  change (if test verifyPR r.left (descriptorCode f)=0 then 0 else
    if test verifyPR r.right (descriptorCode x)=0 then 0 else
      callChildPR.eval (cons (test verifyPR r.left (descriptorCode f)-1)
        (cons (test verifyPR r.right (descriptorCode x)-1) (cons i Fin.elim0)))) = _
  rw [verifyPRParity,verifyPRParity]
  cases hf : verify r.left f with
  | none => simp [valueOptionCode,next,heads,hf,costOption]
  | some fv =>
    cases hx : verify r.right x with
    | none => simp [valueOptionCode,next,heads,hf,hx,costOption]
    | some xv =>
      simp [valueOptionCode,next,heads,hf,hx,callChildParity]

#print axioms checkedCallParity
#print axioms appChildParity
#print axioms callChildParity
#print axioms iteratorChildParity
end FiniteTrace.LazyNumeric
