import FiniteOrderCollapsing.Numeric.LazyWHNumeric
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.KB Aperture.Batch
open LazyMajorant

theorem lengthPackLe (w : Word) : w.length ≤ pack w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have h := encodeBig a (pack w)
    simp [pack]
    omega

def appendPR : PR 2 :=
  let l : PR 2 := .proj 0
  let r : PR 2 := .proj 1
  let rev := one second (two (iterate scanStep) l (pair l .zero))
  one second (two (iterate scanStep) l (pair rev r))

theorem appendPRCorrect (l r : Word) :
    test appendPR (pack l) (pack r) = pack (l++r) := by
  unfold appendPR test
  rw [runOne,runTwo,runPair,runOne,runTwo,runPair]
  change unary second (Aperture.Bridge.test (iterate scanStep) (pack l)
     (encode (unary second (Aperture.Bridge.test (iterate scanStep) (pack l)
       (encode (pack l) (pack [])))) (pack r))) = _
  simp only [scanCorrect,runSecond,decoded,List.append_nil]
  rw [List.take_of_length_le (lengthPackLe l)]
  have h : l.reverse.length ≤ pack l := by simpa using lengthPackLe l
  rw [List.take_of_length_le h,List.reverse_reverse]

def envList : EnvW → List Witness
  | .nil => []
  | .cons w env => w::envList env

def envListCode : List Witness → Nat
  | [] => node 4 []
  | w::ws => node 5 [witnessCode w,envListCode ws]

theorem envListEq (env : EnvW) : envCode env = envListCode (envList env) := by
  induction env using EnvW.rec (motive_1 := fun _ => True) with
  | num _ | clos _ _ _ | iter _ _ _ | joined _ _ _ _ _ => trivial
  | nil => rfl
  | cons w env _ ih => simp [envCode,envList,envListCode,ih]

theorem envListTake (n : Nat) (env : EnvW) :
    envList (env.take n) = (envList env).take n := by
  induction env using EnvW.rec (motive_1 := fun _ => True) generalizing n with
  | num _ | clos _ _ _ | iter _ _ _ | joined _ _ _ _ _ => trivial
  | nil => cases n <;> rfl
  | cons w env _ ih =>
    cases n with
    | zero => rfl
    | succ n => simp [EnvW.take,envList,ih]

theorem envListGet (env : EnvW) (n : Nat) : env.get? n = (envList env)[n]? := by
  induction env using EnvW.rec (motive_1 := fun _ => True) generalizing n with
  | num _ | clos _ _ _ | iter _ _ _ | joined _ _ _ _ _ => trivial
  | nil => simp [EnvW.get?,envList]
  | cons w env _ ih => cases n <;> simp [EnvW.get?,envList,ih]

def envNilPR {k : Nat} : PR k := mkPR 4 []
def envConsPR {k : Nat} (w env : PR k) : PR k := mkPR 5 [w,env]
def envTailPR : PR 1 :=
  eqIf (field 0 (.proj 0)) (numPR 5) (field 2 (.proj 0)) envNilPR
def envHeadPR : PR 1 :=
  eqIf (field 0 (.proj 0)) (numPR 5) (field 1 (.proj 0)) .zero

theorem envTailRun (ws : List Witness) :
    unary envTailPR (envListCode ws) = envListCode ws.tail := by
  cases ws <;> simp [unary,envTailPR,runEq,numPRRun,fieldAll,envListCode,node,PR.eval,cons,unpack_pack,envNilPR,mkPRRun]

def envGetPR : PR 2 := one envHeadPR (two (iterate envTailPR) (.proj 0) (.proj 1))

theorem envDropRun (n : Nat) (ws : List Witness) :
    test (iterate envTailPR) n (envListCode ws) = envListCode (ws.drop n) := by
  rw [runIterate]
  induction n with
  | zero => rfl
  | succ n ih => rw [loop,ih,envTailRun,← List.drop_one,List.drop_drop]

theorem envHeadRun (ws : List Witness) :
    unary envHeadPR (envListCode ws) = (ws[0]?).elim 0 witnessCode := by
  cases ws <;> simp [unary,envHeadPR,runEq,numPRRun,fieldAll,envListCode,node,PR.eval,cons,unpack_pack]

theorem envGetCorrect (env : EnvW) (n : Nat) :
    test envGetPR n (envCode env) = (env.get? n).elim 0 witnessCode := by
  unfold envGetPR test
  rw [runOne,runTwo]
  change unary envHeadPR (Aperture.Bridge.test (iterate envTailPR) n (envCode env)) = _
  rw [envListEq,envDropRun,envHeadRun,List.getElem?_drop,Nat.add_zero,envListGet]

def envScanStep : PR 1 :=
  let rest := one first (.proj 0)
  let acc := one second (.proj 0)
  eqIf (field 0 rest) (numPR 5)
    (pair (field 2 rest) (envConsPR (field 1 rest) acc))
    (.proj 0)

theorem envScanStepRun (p a : List Witness) :
    unary envScanStep (encode (envListCode p) (envListCode a)) =
      match p with
      | [] => encode (envListCode []) (envListCode a)
      | w::ws => encode (envListCode ws) (envListCode (w::a)) := by
  unfold unary
  cases p <;> simp [envScanStep,runEq,numPRRun,fieldAll,envConsPR,mkPRRun,runPair,runOne,runFirst,
    runSecond,envListCode,node,PR.eval,cons,unpack_pack,decoded]

theorem envScanCorrect (n : Nat) (p a : List Witness) :
    test (iterate envScanStep) n (encode (envListCode p) (envListCode a)) =
      encode (envListCode (p.drop n)) (envListCode ((p.take n).reverse++a)) := by
  rw [runIterate]
  induction n generalizing p a with
  | zero => simp [loop]
  | succ n ih =>
    rw [loopStep,envScanStepRun]
    cases p with
    | nil => simp [frozen (envScanStepRun [] a)]
    | cons x p => rw [ih]; simp [List.reverse_cons,List.append_assoc]

def envTakePR : PR 2 :=
  let n : PR 2 := .proj 0
  let env : PR 2 := .proj 1
  let acc := one second (two (iterate envScanStep) n (pair env envNilPR))
  one second (two (iterate envScanStep) n (pair acc envNilPR))

theorem envTakeCorrect (env : EnvW) (n : Nat) :
    test envTakePR n (envCode env) = envCode (env.take n) := by
  unfold envTakePR test
  simp only [runOne,runTwo,runPair,envNilPR,mkPRRun,List.map_nil]
  change unary second (Aperture.Bridge.test (iterate envScanStep) n
    (encode (unary second (Aperture.Bridge.test (iterate envScanStep) n
      (encode (envCode env) (envListCode [])))) (envListCode []))) = _
  rw [envListEq]
  simp only [envScanCorrect,runSecond,decoded,List.append_nil]
  have h : ((envList env).take n).reverse.length ≤ n := by simp; omega
  rw [List.take_of_length_le h,List.reverse_reverse,envListEq,envListTake]

#print axioms appendPRCorrect
#print axioms envGetCorrect
#print axioms envTakeCorrect

def receiptCode (r : Receipt) : Nat := node 0 [r.left,r.right]
def prefixCode (p : Prefix) : Nat := pack (p.map fun a => node 0 [a.1,receiptCode a.2])
def joinReturnCode (r : JoinReturn) : Nat :=
  node 0 [familyCode r.h,r.i,r.steps,valueCode r.selected,valueCode r.arg]
def answerCode (a : Answer) : Nat := node 0 [witnessCode a.wit,a.steps]

def finishCode : Finish → Nat
  | .evalApp i j => node 0 [i,j]
  | .closure => node 1 []
  | .iterator => node 2 []
  | .iterAcc p => node 3 [p]
  | .joined r => node 4 [joinReturnCode r]

def postCode (ss : List Finish) : Nat := pack (ss.map finishCode)

def answerPR {k : Nat} (w steps : PR k) : PR k := mkPR 0 [w,steps]

def finishOnePR : PR 2 :=
  let s : PR 2 := .proj 0
  let a : PR 2 := .proj 1
  let w := field 1 a
  let c := field 2 a
  let j := field 1 s
  let i := field 2 s
  let four := numPR 4
  let join := mkPR 3 [mkPR 1 [field 1 j,field 5 j],field 2 j,
    add (add (field 3 j) c) four,w]
  dispatch (field 0 s) 0 [
    answerPR w (add (add (add j i) c) four),
    answerPR w (inc c),
    answerPR w (inc c),
    answerPR w (add (add j c) four),
    answerPR join (numPR 1)]

theorem casesOne (a : Nat) (f : Fin 1 → Nat) :
    Fin.cases (motive := fun _ : Fin 2 => Nat) a f 1 = f 0 := rfl

theorem finishOneParity (s : Finish) (a : Answer) :
    test finishOnePR (finishCode s) (answerCode a) = answerCode (s.run a) := by
  cases s <;>
    simp [finishOnePR,test,dispatchRun,fieldAll,finishCode,answerPR,answerCode,node,PR.eval,cons,
      unpack_pack,mkPRRun,runAdd,runInc,numPRRun,Finish.run,JoinReturn.wrap,witnessCode,familyCode,joinReturnCode,
      casesOne]

def finishStepPR : PR 1 :=
  let post := one first (.proj 0)
  let ans := one second (.proj 0)
  chooseZero post (.proj 0)
    (pair (tl post) (two finishOnePR (hd post) ans))

theorem finishStepRun (ss : List Finish) (a : Answer) :
    unary finishStepPR (encode (postCode ss) (answerCode a)) =
    match ss with
    | [] => encode (postCode []) (answerCode a)
    | s::ss => encode (postCode ss) (answerCode (s.run a)) := by
  unfold unary
  cases ss <;>
    simp [finishStepPR,runChoose,runOne,runFirst,runSecond,runPair,runTwo,runTl,runHd,PR.eval,cons,
      decoded,postCode,finishOneParity]

def finishPR : PR 2 :=
  one second (two (iterate finishStepPR) (.proj 0) (pair (.proj 0) (.proj 1)))

theorem finishLoop (ss : List Finish) (a : Answer) (fuel : Nat) (hf : ss.length≤fuel) :
    loop (unary finishStepPR) fuel (encode (postCode ss) (answerCode a)) =
      encode 0 (answerCode (finish ss a)) := by
  induction ss generalizing a fuel with
  | nil =>
    have h : unary finishStepPR (encode (postCode []) (answerCode a)) = encode (postCode []) (answerCode a) := finishStepRun [] a
    exact frozen h fuel
  | cons s ss ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      rw [loopStep,finishStepRun]
      exact ih (s.run a) fuel (by simp at hf; omega)

theorem finishParity (ss : List Finish) (a : Answer) :
    test finishPR (postCode ss) (answerCode a) = answerCode (finish ss a) := by
  unfold finishPR test
  rw [runOne,runTwo,runPair]
  change unary second (Aperture.Bridge.test (iterate finishStepPR) (postCode ss)
    (encode (postCode ss) (answerCode a))) = _
  rw [runIterate,finishLoop,runSecond,decoded]
  simpa [postCode] using lengthPackLe (ss.map finishCode)

def openCode (w : Witness) (x : StructuralMajorant.Value) (r : Receipt)
    (p : Prefix) (returns : List JoinReturn) : Nat :=
  node 0 [witnessCode w,valueCode x,receiptCode r,prefixCode p,pack (returns.map joinReturnCode)]

def openStepPR : PR 1 :=
  let s : PR 1 := .proj 0
  let w := field 1 s
  let x := field 2 s
  let r := field 3 s
  let p := field 4 s
  let k := field 5 s
  let h := field 1 w
  let i := field 2 w
  let steps := field 3 w
  let child := field 4 w
  let newReceipt := mkPR 0 [steps,.zero]
  let newSuffix := two appendPR p (packPR [mkPR 0 [.zero,r],mkPR 0 [i,mkPR 0 [.zero,.zero]]])
  let newReturn := mkPR 0 [h,i,steps,one majorPR child,x]
  eqIf (field 0 w) (numPR 3)
    (mkPR 0 [child,x,newReceipt,newSuffix,consPR newReturn k]) s

theorem prefixAppend (p q : Prefix) : prefixCode (p++q) =
    pack ((p.map fun a => node 0 [a.1,receiptCode a.2]) ++ (q.map fun a => node 0 [a.1,receiptCode a.2])) := by
  simp [prefixCode]

theorem majorEval (w : Witness) :
    majorPR.eval (cons (witnessCode w) Fin.elim0) = valueCode w.major := majorParity w

theorem openStepRun (w : Witness) (x : StructuralMajorant.Value) (r : Receipt)
    (p : Prefix) (returns : List JoinReturn) :
    unary openStepPR (openCode w x r p returns) =
    match w with
    | .joined h i steps child =>
      openCode child x ⟨steps,0⟩ (p++[(0,r),(i,emptyReceipt)]) (⟨h,i,steps,child.major,x⟩::returns)
    | _ => openCode w x r p returns := by
  cases w with
  | num _ | clos _ _ | iter _ _ =>
    simp [unary,openStepPR,openCode,runEq,numPRRun,fieldAll,witnessCode,node,PR.eval,cons,unpack_pack]
  | joined h i steps child =>
    simp [unary,openStepPR,openCode,runEq,numPRRun,fieldAll,witnessCode,node,PR.eval,cons,unpack_pack,
      mkPRRun,runTwo,runOne,majorEval,consPR,runInc,runPair,prefixCode,receiptCode,joinReturnCode,
      appendPRCorrect,packPRRun,emptyReceipt]
    rfl

theorem witnessChildSmall (h : StructuralMajorant.Family) (i steps : Nat) (child : Witness) :
    witnessCode child < witnessCode (.joined h i steps child) := by
  simp only [witnessCode,node]
  apply packChild
  simp

def openPR : PR 3 :=
  let w : PR 3 := .proj 0
  let x : PR 3 := .proj 1
  let r : PR 3 := .proj 2
  two (iterate openStepPR) w (mkPR 0 [w,x,r,.zero,.zero])

theorem openLoop (w : Witness) (x : StructuralMajorant.Value) (r : Receipt)
    (p : Prefix) (returns : List JoinReturn) (fuel : Nat) (hf : witnessCode w ≤ fuel) :
    loop (unary openStepPR) fuel (openCode w x r p returns) =
    openCode (openCall w x r).fn x (openCall w x r).receipt
      (p++(openCall w x r).suffix) ((openCall w x r).returns++returns) := by
  induction w using Witness.rec (motive_2 := fun _ => True) generalizing r p returns fuel with
  | num _ | clos _ _ _ | iter _ _ _ =>
    simp [openCall]
    apply frozen
    exact openStepRun .. 
  | joined h i steps child ih =>
    have hlt := witnessChildSmall h i steps child
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [loopStep,openStepRun,ih _ _ _ _ (by omega)]
      simp [openCall,List.append_assoc]
  | nil | cons _ _ _ _ => trivial

theorem openPRParity (w : Witness) (x : StructuralMajorant.Value) (r : Receipt) :
    openPR.eval (cons (witnessCode w) (cons (valueCode x) (cons (receiptCode r) Fin.elim0))) =
      openCode (openCall w x r).fn x (openCall w x r).receipt
        (openCall w x r).suffix (openCall w x r).returns := by
  unfold openPR
  rw [runTwo,mkPRRun]
  change Aperture.Bridge.test (iterate openStepPR) (witnessCode w) (openCode w x r [] []) = _
  rw [runIterate,openLoop _ _ _ _ _ _ (Nat.le_refl _)]
  simp

#print axioms finishParity
#print axioms openPRParity
end FiniteTrace.LazyNumeric

