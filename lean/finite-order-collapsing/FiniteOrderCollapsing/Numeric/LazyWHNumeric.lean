import FiniteOrderCollapsing.Numeric.LazyNumericOps
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.KB Aperture.Batch
open StructuralMajorant (Expr Value Family)
open LazyMajorant

def descriptorCode : ExprD → Nat
  | .head v => node 0 [valueCode v]
  | .eval e env => node 1 [exprCode e,valuesCode env]
  | .apply f x => node 2 [descriptorCode f,descriptorCode x]
  | .invoke f x => node 3 [valueCode f,valueCode x]
  | .iter n f x => node 4 [n,valueCode f,descriptorCode x]
  | .member h n => node 5 [familyCode h,n]

def whFrameCode : Frame → Nat
  | .awaitF x => node 0 [descriptorCode x]
  | .awaitX f => node 1 [valueCode f]

def whMachineCode (m : Machine) : Nat :=
  node 0 [descriptorCode m.task,pack (m.stack.map whFrameCode)]

def optionCode (m : Option Machine) : Nat := m.elim 0 (fun m => whMachineCode m+1)

def dispatch {k : Nat} (tag : PR k) : Nat → List (PR k) → PR k
  | _,[] => .zero
  | i,a::as => eqIf tag (numPR i) a (dispatch tag (i+1) as)

theorem dispatchRun {k : Nat} (tag : PR k) (i : Nat) (bs : List (PR k)) (xs : Fin k → Nat) :
    (dispatch tag i bs).eval xs =
    if i≤tag.eval xs then ((bs.map (fun f => f.eval xs))[tag.eval xs-i]?).getD 0 else 0 := by
  induction bs generalizing i with
  | nil => simp [dispatch,PR.eval]
  | cons b bs ih =>
    simp only [dispatch,runEq,numPRRun,ih,List.map_cons]
    by_cases eq : tag.eval xs=i
    · simp [eq]
    · by_cases lt : tag.eval xs<i
      · simp [eq,show ¬i≤tag.eval xs by omega,show ¬i+1≤tag.eval xs by omega]
      · have e : tag.eval xs-i=(tag.eval xs-(i+1))+1 := by omega
        simp [eq,show i≤tag.eval xs by omega,show i+1≤tag.eval xs by omega,e]

def consPR {k : Nat} (x xs : PR k) : PR k := inc (pair x xs)
def statePR {k : Nat} (d stack : PR k) : PR k := inc (mkPR 0 [d,stack])
def lookupPR {k : Nat} (i w : PR k) : PR k := hd (two (iterate tails) i w)

theorem lookupPRRun {k : Nat} (i w : PR k) (xs : Fin k → Nat) (vs : Word) (h : w.eval xs = pack vs) :
    (lookupPR i w).eval xs = (vs[i.eval xs]?).getD 0 := by
  rw [lookupPR,runHd,runTwo,h,dropCode,headPacked,headEq,List.getElem?_drop,Nat.add_zero]

theorem consPRRun {k : Nat} (x w : PR k) (xs : Fin k → Nat) (vs : Word) (h : w.eval xs = pack vs) :
    (consPR x w).eval xs = pack (x.eval xs::vs) := by simp [consPR,runInc,runPair,h,pack]

theorem statePRRun {k : Nat} (d stack : PR k) (xs : Fin k → Nat) :
    (statePR d stack).eval xs = node 0 [d.eval xs,stack.eval xs]+1 := by
  simp [statePR,runInc,mkPRRun]

def taskP : PR 1 := field 1 (.proj 0)
def stackP : PR 1 := field 2 (.proj 0)
def argP (i : Nat) : PR 1 := field i taskP

def whHeadPR : PR 1 :=
  let k := stackP
  let fv := argP 1
  let fr := hd k
  let rest := tl k
  chooseZero k .zero
    (dispatch (field 0 fr) 0 [
      statePR (field 1 fr) (consPR (mkPR 1 [fv]) rest),
      statePR (mkPR 3 [field 1 fr,fv]) rest])

def whEvalPR : PR 1 :=
  let k := stackP
  let e := argP 1
  let env := argP 2
  let b := field 1 e
  let selected := lookupPR b env
  dispatch (field 0 e) 0 [
    chooseZero selected .zero (statePR (mkPR 0 [selected]) k),
    statePR (mkPR 0 [mkPR 0 [b,two takePR (one pred (one widthPR b)) env]]) k,
    statePR (mkPR 2 [mkPR 1 [b,env],mkPR 1 [field 2 e,env]]) k,
    statePR (mkPR 0 [mkPR 3 [mkPR 0 []]]) k]

def whApplyPR : PR 1 :=
  statePR (argP 1) (consPR (mkPR 0 [argP 2]) stackP)

def whInvokePR : PR 1 :=
  let k := stackP
  let f := argP 1
  let x := argP 2
  let a := field 1 f
  let b := field 2 f
  dispatch (field 0 f) 0 [
    statePR (mkPR 1 [a,consPR x b]) k,
    statePR (mkPR 0 [mkPR 2 [a,x]]) k,
    statePR (mkPR 4 [a,b,mkPR 0 [x]]) k,
    statePR (mkPR 0 [mkPR 3 [mkPR 1 [a,x]]]) k]

def whIterPR : PR 1 :=
  let k := stackP
  let n := argP 1
  let f := argP 2
  let x := argP 3
  chooseZero n
    (statePR x k)
    (statePR (mkPR 2 [mkPR 0 [f],mkPR 4 [one pred n,f,x]]) k)

def whMemberPR : PR 1 :=
  let k := stackP
  let h := argP 1
  let n := argP 2
  dispatch (field 0 h) 0 [
    statePR (mkPR 0 [mkPR 1 [n]]) k,
    statePR (mkPR 2 [mkPR 5 [field 1 h,n],mkPR 0 [field 2 h]]) k]

def whStepPR : PR 1 :=
  dispatch (field 0 taskP) 0 [whHeadPR,whEvalPR,whApplyPR,whInvokePR,whIterPR,whMemberPR]

theorem fieldNodeRun {k : Nat} {xs : Fin k → Nat} {f : PR k} {tag : Nat} {fields : List Nat}
    (h : f.eval xs = node tag fields) (i : Nat) :
    (field i f).eval xs = ((tag::fields)[i]?).getD 0 :=
  fieldRun i f xs _ h

theorem whTaskRun (m : Machine) :
    unary taskP (whMachineCode m) = descriptorCode m.task := by
  unfold unary taskP
  rw [fieldNodeRun (show (.proj 0 : PR 1).eval _ = node 0 [descriptorCode m.task,pack (m.stack.map whFrameCode)] from rfl)]
  rfl

theorem whStackRun (m : Machine) :
    unary stackP (whMachineCode m) = pack (m.stack.map whFrameCode) := by
  unfold unary stackP
  rw [fieldNodeRun (show (.proj 0 : PR 1).eval _ = node 0 [descriptorCode m.task,pack (m.stack.map whFrameCode)] from rfl)]
  rfl

theorem valuePositive (v : Value) : 0 < valueCode v := by
  cases v <;> simp [valueCode,node,pack]


theorem fieldAll {k : Nat} (i : Nat) (f : PR k) (xs : Fin k → Nat) :
    (field i f).eval xs = ((unpack (f.eval xs))[i]?).getD 0 :=
  fieldRun i f xs _ (pack_unpack _).symm

theorem lookupAll {k : Nat} (i f : PR k) (xs : Fin k → Nat) :
    (lookupPR i f).eval xs = ((unpack (f.eval xs))[i.eval xs]?).getD 0 :=
  lookupPRRun i f xs _ (pack_unpack _).symm

theorem whStepSelect (d : ExprD) (k : List Frame) :
    unary whStepPR (whMachineCode ⟨d,k⟩) =
    unary (match d with
      | .head _ => whHeadPR
      | .eval _ _ => whEvalPR
      | .apply _ _ => whApplyPR
      | .invoke _ _ => whInvokePR
      | .iter _ _ _ => whIterPR
      | .member _ _ => whMemberPR) (whMachineCode ⟨d,k⟩) := by
  cases d <;> simp [unary,whStepPR,dispatchRun,fieldAll,taskP,whMachineCode,descriptorCode,node,PR.eval,cons,unpack_pack]

@[simp] theorem packNil : pack [] = 0 := rfl
@[simp] theorem packedHead (a : Nat) (xs : Word) : (decode (pack (a::xs)-1)).1 = a := by simp [pack,decoded]
@[simp] theorem packedTail (a : Nat) (xs : Word) : (decode (pack (a::xs)-1)).2 = pack xs := by simp [pack,decoded]
@[simp] theorem packedPositive (a : Nat) (xs : Word) : pack (a::xs) ≠ 0 := by simp [pack]

theorem whHeadParity (v : Value) (k : List Frame) :
    unary whHeadPR (whMachineCode ⟨.head v,k⟩) = optionCode (step ⟨.head v,k⟩) := by
  cases k with
  | nil =>
    simp [unary,whHeadPR,runChoose,stackP,fieldAll,whMachineCode,node,PR.eval,cons,unpack_pack,optionCode,step]
  | cons fr k =>
    cases fr <;>
      simp [unary,whHeadPR,runChoose,stackP,argP,taskP,dispatchRun,fieldAll,whMachineCode,node,
        PR.eval,cons,unpack_pack,optionCode,step,descriptorCode,whFrameCode,runHd,runTl,statePRRun,consPR,runInc,runPair,mkPRRun] <;> rfl


theorem valueNonzero (v : Value) : valueCode v ≠ 0 := Nat.ne_of_gt (valuePositive v)

theorem predEval (n : Nat) : pred.eval (cons n Fin.elim0) = n-1 := runPred n
theorem widthEval (e : Expr) : widthPR.eval (cons (exprCode e) Fin.elim0) = StructuralMajorant.width e := widthParity e

theorem whEvalParity (e : Expr) (env : List Value) (k : List Frame) :
    unary whEvalPR (whMachineCode ⟨.eval e env,k⟩) = optionCode (step ⟨.eval e env,k⟩) := by
  cases e with
  | var i =>
    cases h : env[i]? with
    | none =>
      simp [unary,whEvalPR,dispatchRun,runChoose,stackP,argP,taskP,fieldAll,whMachineCode,node,
        PR.eval,cons,unpack_pack,optionCode,step,descriptorCode,exprCode,lookupAll,valuesPack,h]
    | some v =>
      simp [unary,whEvalPR,dispatchRun,runChoose,stackP,argP,taskP,fieldAll,whMachineCode,node,
        PR.eval,cons,unpack_pack,optionCode,step,descriptorCode,exprCode,lookupAll,valuesPack,h,valueNonzero,
        statePRRun,mkPRRun]
  | lam b =>
    simp [unary,whEvalPR,dispatchRun,stackP,argP,taskP,fieldAll,whMachineCode,node,
      PR.eval,cons,unpack_pack,optionCode,step,descriptorCode,exprCode,statePRRun,mkPRRun,
      runTwo,runOne,predEval,widthEval,valuesTake,valueCode]
  | app f x =>
    simp [unary,whEvalPR,dispatchRun,stackP,argP,taskP,fieldAll,whMachineCode,node,
      PR.eval,cons,unpack_pack,optionCode,step,descriptorCode,exprCode,statePRRun,mkPRRun]
  | draw =>
    simp [unary,whEvalPR,dispatchRun,stackP,argP,taskP,fieldAll,whMachineCode,node,
      PR.eval,cons,unpack_pack,optionCode,step,descriptorCode,exprCode,statePRRun,mkPRRun,valueCode,familyCode]

theorem whApplyParity (f x : ExprD) (k : List Frame) :
    unary whApplyPR (whMachineCode ⟨.apply f x,k⟩) = optionCode (step ⟨.apply f x,k⟩) := by
  simp [unary,whApplyPR,stackP,argP,taskP,fieldAll,whMachineCode,node,PR.eval,cons,
    unpack_pack,optionCode,step,descriptorCode,whFrameCode,statePRRun,mkPRRun,consPR,runInc,runPair]
  rfl

theorem whInvokeParity (f x : Value) (k : List Frame) :
    unary whInvokePR (whMachineCode ⟨.invoke f x,k⟩) = optionCode (step ⟨.invoke f x,k⟩) := by
  cases f <;>
    simp [unary,whInvokePR,dispatchRun,stackP,argP,taskP,fieldAll,whMachineCode,node,PR.eval,cons,
      unpack_pack,optionCode,step,descriptorCode,valueCode,familyCode,statePRRun,mkPRRun,consPR,runInc,runPair,valuesCode]

theorem whIterParity (n : Nat) (f : Value) (x : ExprD) (k : List Frame) :
    unary whIterPR (whMachineCode ⟨.iter n f x,k⟩) = optionCode (step ⟨.iter n f x,k⟩) := by
  cases n <;>
    simp [unary,whIterPR,runChoose,stackP,argP,taskP,fieldAll,whMachineCode,node,PR.eval,cons,
      unpack_pack,optionCode,step,descriptorCode,statePRRun,mkPRRun,runOne,predEval]

theorem whMemberParity (h : Family) (n : Nat) (k : List Frame) :
    unary whMemberPR (whMachineCode ⟨.member h n,k⟩) = optionCode (step ⟨.member h n,k⟩) := by
  cases h <;>
    simp [unary,whMemberPR,dispatchRun,stackP,argP,taskP,fieldAll,whMachineCode,node,PR.eval,cons,
      unpack_pack,optionCode,step,descriptorCode,valueCode,familyCode,statePRRun,mkPRRun]

theorem whStepParity (m : Machine) :
    unary whStepPR (whMachineCode m) = optionCode (step m) := by
  rcases m with ⟨d,k⟩
  rw [whStepSelect]
  cases d with
  | head v => exact whHeadParity v k
  | eval e env => exact whEvalParity e env k
  | apply f x => exact whApplyParity f x k
  | invoke f x => exact whInvokeParity f x k
  | iter n f x => exact whIterParity n f x k
  | member h n => exact whMemberParity h n k


def optStepPR : PR 1 :=
  chooseZero (.proj 0) .zero (one whStepPR (one pred (.proj 0)))

theorem optStepParity (m : Option Machine) :
    unary optStepPR (optionCode m) = optionCode (m.bind step) := by
  cases m with
  | none => rfl
  | some m =>
    unfold unary optStepPR
    rw [runChoose,runOne,runOne,runPred]
    change (if whMachineCode m+1=0 then 0 else unary whStepPR (whMachineCode m+1-1)) = _
    simp [whStepParity,optionCode]

def runPR : PR 2 :=
  two (iterate optStepPR) (.proj 0) (inc (.proj 1))

theorem runLoopParity (n : Nat) (m : Option Machine) :
    loop (unary optStepPR) n (optionCode m) = optionCode (m.bind (run n)) := by
  induction n generalizing m with
  | zero => cases m <;> rfl
  | succ n ih =>
    rw [loopStep,optStepParity,ih]
    cases m with
    | none => rfl
    | some m => rfl

theorem runPRParity (n : Nat) (m : Machine) :
    test runPR n (whMachineCode m) = optionCode (run n m) := by
  unfold runPR test
  rw [runTwo,runInc]
  change Aperture.Bridge.test (iterate optStepPR) n (whMachineCode m+1) = _
  rw [runIterate]
  exact runLoopParity n (some m)

def valueOptionCode (v : Option Value) : Nat := v.elim 0 (fun v => valueCode v+1)

def resultPR : PR 1 :=
  let m := one pred (.proj 0 : PR 1)
  let stack := field 2 m
  let task := field 1 m
  chooseZero (.proj 0) .zero
    (chooseZero stack (chooseZero (field 0 task) (inc (field 1 task)) .zero) .zero)

theorem resultPRParity (m : Option Machine) :
    unary resultPR (optionCode m) = valueOptionCode (m.bind result) := by
  cases m with
  | none => rfl
  | some m =>
    rcases m with ⟨d,k⟩
    cases k <;> cases d <;>
      simp [unary,resultPR,runChoose,runOne,predEval,runInc,fieldAll,whMachineCode,node,PR.eval,cons,
        unpack_pack,optionCode,valueOptionCode,result,descriptorCode]

def verifyPR : PR 2 :=
  one resultPR (two runPR (.proj 0) (mkPR 0 [.proj 1,.zero]))

theorem verifyPRParity (n : Nat) (d : ExprD) :
    test verifyPR n (descriptorCode d) = valueOptionCode (verify n d) := by
  unfold verifyPR test
  rw [runOne,runTwo,mkPRRun]
  change unary resultPR (Aperture.Bridge.test runPR n (whMachineCode ⟨d,[]⟩)) = _
  rw [runPRParity,resultPRParity]
  rfl

#print axioms verifyPRParity
#print axioms whStepParity
#print axioms whStepSelect
#print axioms whHeadParity
end FiniteTrace.LazyNumeric