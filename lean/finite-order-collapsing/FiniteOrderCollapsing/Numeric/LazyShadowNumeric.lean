import FiniteOrderCollapsing.Numeric.LazyShadowOps
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.KB Aperture.Batch
open LazyMajorant

def mapStepPR (f : PR 1) : PR 1 :=
  let r := one first (.proj 0)
  let a := one second (.proj 0)
  chooseZero r (.proj 0) (pair (tl r) (inc (pair (one f (hd r)) a)))

theorem mapStepRun (f : PR 1) (p a : Word) :
    unary (mapStepPR f) (encode (pack p) (pack a)) =
    match p with
    | [] => encode 0 (pack a)
    | x::xs => encode (pack xs) (pack (unary f x::a)) := by
  unfold unary
  cases p <;> simp [mapStepPR,runChoose,runOne,runFirst,runSecond,runPair,runTl,runHd,runInc,
    PR.eval,cons,decoded] <;> rfl

theorem mapScanRun (f : PR 1) (n : Nat) (p a : Word) :
    test (iterate (mapStepPR f)) n (encode (pack p) (pack a)) =
      encode (pack (p.drop n)) (pack (((p.take n).map (unary f)).reverse++a)) := by
  rw [runIterate]
  induction n generalizing p a with
  | zero => simp [loop]
  | succ n ih =>
    rw [loopStep,mapStepRun]
    cases p with
    | nil => exact frozen (mapStepRun f [] a) n
    | cons x p => rw [ih]; simp [List.reverse_cons,List.append_assoc]

def mapAllPR (f : PR 1) : PR 1 :=
  let w : PR 1 := .proj 0
  let rev := one second (two (iterate (mapStepPR f)) w (pair w .zero))
  one second (two (iterate scanStep) w (pair rev .zero))

theorem mapAllRun (f : PR 1) (p : Word) :
    unary (mapAllPR f) (pack p) = pack (p.map (unary f)) := by
  unfold unary mapAllPR
  rw [runOne,runTwo,runPair,runOne,runTwo,runPair]
  change unary second (Aperture.Bridge.test (iterate scanStep) (pack p)
    (encode (unary second (Aperture.Bridge.test (iterate (mapStepPR f)) (pack p)
      (encode (pack p) (pack [])))) (pack []))) = _
  simp only [mapScanRun,scanCorrect,runSecond,decoded,List.append_nil]
  rw [List.take_of_length_le (lengthPackLe p)]
  have h : (p.map (unary f)).reverse.length ≤ pack p := by simpa using lengthPackLe p
  rw [List.take_of_length_le h,List.reverse_reverse]
  rfl

def wrapReturnPR : PR 1 := mkPR 4 [.proj 0]

theorem wrapReturnRun (rs : List JoinReturn) :
    unary (mapAllPR wrapReturnPR) (pack (rs.map joinReturnCode)) =
      postCode (rs.map Finish.joined) := by
  rw [mapAllRun]
  simp only [postCode,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro r _
  unfold unary wrapReturnPR
  rw [mkPRRun]
  rfl

def three {k : Nat} (f : PR 3) (a b c : PR k) : PR k :=
  .comp f (Fin.cases a (Fin.cases b (fun _ => c)))

theorem runThree {k : Nat} (f : PR 3) (a b c : PR k) (xs : Fin k → Nat) :
    (three f a b c).eval xs = f.eval (cons (a.eval xs) (cons (b.eval xs) (cons (c.eval xs) Fin.elim0))) := by
  unfold three
  rw [PR.eval]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.elim0 l) k) j) i

def slotPR {k : Nat} (p i r : PR k) : PR k := two appendPR p (packPR [mkPR 0 [i,r]])
def zeroReceiptPR {k : Nat} : PR k := mkPR 0 [.zero,.zero]

theorem slotPRRun {k : Nat} (p i r : PR k) (xs : Fin k → Nat) (q : Prefix) (a : Receipt)
    (hp : p.eval xs=prefixCode q) (hr : r.eval xs=receiptCode a) :
    (slotPR p i r).eval xs = prefixCode (slot q (i.eval xs) a) := by
  rw [slotPR,runTwo,hp,packPRRun,List.map_cons,List.map_nil,mkPRRun]
  simp only [List.map_cons,List.map_nil,hr]
  unfold prefixCode slot
  rw [appendPRCorrect,List.map_append]
  rfl

def kCode : K → Nat
  | .done => node 0 []
  | .arg x env p post k => node 1 [exprCode (StructuralMajorant.emit x),envCode env,prefixCode p,postCode post,kCode k]
  | .fn f p post k => node 2 [answerCode f,prefixCode p,postCode post,kCode k]
  | .more total j f p r post k => node 3 [total,j,witnessCode f,prefixCode p,receiptCode r,postCode post,kCode k]

def shadowCode : Shadow → Nat
  | .eval e env p post k => node 0 [exprCode (StructuralMajorant.emit e),envCode env,prefixCode p,postCode post,kCode k]
  | .call f x p r post k => node 1 [witnessCode f,witnessCode x,prefixCode p,receiptCode r,postCode post,kCode k]
  | .ret a k => node 2 [answerCode a,kCode k]

def shadowOption (s : Option Shadow) : Nat := s.elim 0 (fun s => shadowCode s+1)

def shadowRetPR {k : Nat} (a l : PR k) := inc (mkPR 2 [a,l])
def shadowEvalPR {k : Nat} (e env p post l : PR k) := inc (mkPR 0 [e,env,p,post,l])
def shadowCallPR {k : Nat} (f x p r post l : PR k) := inc (mkPR 1 [f,x,p,r,post,l])
def ds : PR 2 := .proj 1

def stepEvalPR : PR 2 :=
  let e := field 1 ds
  let env := field 2 ds
  let p := field 3 ds
  let post := field 4 ds
  let k := field 5 ds
  let b := field 1 e
  let selected := two envGetPR b env
  let x := field 2 e
  let drawWitness := mkPR 3 [mkPR 0 [],.proj 0,numPR 1,mkPR 0 [.proj 0]]
  dispatch (field 0 e) 0 [
    chooseZero selected .zero (shadowRetPR (two finishPR post (answerPR selected (numPR 1))) k),
    shadowRetPR (two finishPR post (answerPR (mkPR 1 [b,two envTakePR (one pred (one widthPR b)) env]) (numPR 1))) k,
    shadowEvalPR b env (slotPR p (numPR 4) zeroReceiptPR) .zero (mkPR 1 [x,env,p,post,k]),
    shadowRetPR (two finishPR post (answerPR drawWitness (numPR 1))) k]

def stepCallPR : PR 2 :=
  let f := field 1 ds
  let x := field 2 ds
  let p := field 3 ds
  let r := field 4 ds
  let post := field 5 ds
  let k := field 6 ds
  let o := three openPR f (one majorPR x) r
  let f' := field 1 o
  let r' := field 3 o
  let p' := two appendPR p (field 4 o)
  let post' := two appendPR (one (mapAllPR wrapReturnPR) (field 5 o)) post
  let a := field 1 f'
  let b := field 2 f'
  dispatch (field 0 f') 0 [
    shadowRetPR (two finishPR post' (answerPR (mkPR 2 [a,x]) (numPR 1))) k,
    shadowEvalPR a (envConsPR x b) (slotPR p' .zero r') (consPR (mkPR 1 []) post') k,
    shadowRetPR (answerPR x (numPR 1)) (mkPR 3 [a,.zero,b,p',r',post',k])]

def stepRetPR : PR 2 :=
  let a := field 1 ds
  let k := field 2 ds
  let aw := field 1 a
  let an := field 2 a
  let kp := field 1 k
  let kq := field 2 k
  let kr := field 3 k
  let ks := field 4 k
  let kt := field 5 k
  let post := field 6 k
  let parent := field 7 k
  let n := sub kp kq
  let i := sub (add n n) (numPR 1)
  dispatch (field 0 k) 0 [
    .zero,
    shadowEvalPR kp kq (slotPR kr (numPR 2) zeroReceiptPR) .zero (mkPR 2 [a,kr,ks,kt]),
    shadowCallPR (field 1 kp) aw (slotPR kq .zero zeroReceiptPR) (mkPR 0 [field 2 kp,an])
      (consPR (mkPR 0 [field 2 kp,an]) kr) ks,
    ltIf kq kp
      (shadowCallPR kr aw (slotPR ks i kt) (mkPR 0 [.zero,an]) (packPR [mkPR 3 [an]])
        (mkPR 3 [kp,inc kq,kr,ks,kt,post,parent]))
      (shadowRetPR (two finishPR (consPR (mkPR 2 []) post) a) parent)]

def shadowStepPR : PR 2 := dispatch (field 0 ds) 0 [stepEvalPR,stepCallPR,stepRetPR]

theorem shadowDispatch (n : Nat) (s : Shadow) :
    test shadowStepPR n (shadowCode s) =
    test (match s with | .eval .. => stepEvalPR | .call .. => stepCallPR | .ret .. => stepRetPR) n (shadowCode s) := by
  cases s <;> simp [test,shadowStepPR,dispatchRun,fieldAll,ds,shadowCode,node,PR.eval,cons,unpack_pack,casesOne]


theorem witnessNonzero (w : Witness) : witnessCode w ≠ 0 := by
  cases w <;> simp [witnessCode,node]

theorem finishRaw (ss : List Finish) (w : Witness) (n : Nat) :
    test finishPR (postCode ss) (node 0 [witnessCode w,n]) = answerCode (finish ss ⟨w,n⟩) :=
  finishParity ss ⟨w,n⟩

theorem slotRaw (p : Prefix) (i : Nat) (r : Receipt) :
    test appendPR (prefixCode p) (pack [node 0 [i,receiptCode r]]) = prefixCode (slot p i r) := by
  unfold prefixCode slot
  rw [appendPRCorrect,List.map_append]
  rfl

theorem zeroReceiptCode : node 0 [0,0] = receiptCode emptyReceipt := rfl


theorem envGetEval (env : EnvW) (n : Nat) :
    envGetPR.eval (cons n (cons (envCode env) Fin.elim0)) = (env.get? n).elim 0 witnessCode := envGetCorrect env n

theorem envTakeEval (env : EnvW) (n : Nat) :
    envTakePR.eval (cons n (cons (envCode env) Fin.elim0)) = envCode (env.take n) := envTakeCorrect env n

theorem finishRawEval (ss : List Finish) (w : Witness) (n : Nat) :
    finishPR.eval (cons (postCode ss) (cons (pack [0,witnessCode w,n]) Fin.elim0)) = answerCode (finish ss ⟨w,n⟩) :=
  finishRaw ss w n

theorem slotRawEval (p : Prefix) (i : Nat) (r : Receipt) :
    appendPR.eval (cons (prefixCode p) (cons (pack [pack [0,i,receiptCode r]]) Fin.elim0)) = prefixCode (slot p i r) :=
  slotRaw p i r


theorem finishLamEval (post : List Finish) (b : Aperture.Pure.S) (env : EnvW) :
    finishPR.eval (cons (postCode post)
      (cons (pack [0, pack [1,exprCode (StructuralMajorant.emit b),envCode env],1]) Fin.elim0)) =
      answerCode (finish post ⟨.clos b env,1⟩) := by
  simpa [witnessCode,node] using finishRawEval post (.clos b env) 1

theorem finishDrawEval (post : List Finish) (n : Nat) :
    finishPR.eval (cons (postCode post)
      (cons (pack [0,pack [3,pack [0],n,1,pack [0,n]],1]) Fin.elim0)) =
      answerCode (finish post ⟨.joined .allNumerals n 1 (.num n),1⟩) := by
  simpa [witnessCode,node,familyCode] using finishRawEval post (.joined .allNumerals n 1 (.num n)) 1

theorem slotZeroEval (p : Prefix) (i : Nat) :
    appendPR.eval (cons (prefixCode p) (cons (pack [pack [0,i,pack [0,0,0]]]) Fin.elim0)) =
      prefixCode (slot p i emptyReceipt) := slotRawEval p i emptyReceipt

theorem evalStepParity (n : Nat) (e : Aperture.Pure.S) (env : EnvW) (p : Prefix) (post : List Finish) (k : K) :
    test stepEvalPR n (shadowCode (.eval e env p post k)) = shadowOption (sourceStep n (.eval e env p post k)) := by
  cases e with
  | var i =>
    cases h : env.get? i with
    | none =>
      simp [test,stepEvalPR,dispatchRun,ds,fieldAll,shadowCode,node,PR.eval,cons,unpack_pack,casesOne,
        StructuralMajorant.emit,exprCode,runTwo,envGetEval,h,runChoose,shadowOption,sourceStep]
    | some w =>
      simp [test,stepEvalPR,dispatchRun,ds,fieldAll,shadowCode,node,PR.eval,cons,unpack_pack,casesOne,
        StructuralMajorant.emit,exprCode,runTwo,envGetEval,h,runChoose,witnessNonzero,
        shadowRetPR,answerPR,mkPRRun,runInc,numPRRun,finishRawEval,shadowOption,sourceStep]
  | lam b =>
    simp [test,stepEvalPR,dispatchRun,ds,fieldAll,shadowCode,node,PR.eval,cons,unpack_pack,casesOne,
      StructuralMajorant.emit,exprCode,runTwo,runOne,runPred,widthParity,envTakeEval,
      shadowRetPR,answerPR,mkPRRun,runInc,numPRRun,finishLamEval,shadowOption,sourceStep]
  | app f x =>
    simp [test,stepEvalPR,dispatchRun,ds,fieldAll,shadowCode,node,PR.eval,cons,unpack_pack,casesOne,
      StructuralMajorant.emit,exprCode,shadowEvalPR,slotPR,zeroReceiptPR,mkPRRun,runInc,runTwo,
      packPRRun,numPRRun,slotZeroEval,sourceStep,shadowOption,kCode,postCode]
  | draw =>
    simp [test,stepEvalPR,dispatchRun,ds,fieldAll,shadowCode,node,PR.eval,cons,unpack_pack,casesOne,
      StructuralMajorant.emit,exprCode,shadowRetPR,answerPR,mkPRRun,runInc,runTwo,numPRRun,
      finishDrawEval,shadowOption,sourceStep]


theorem finishIterEndEval (post : List Finish) (a : Answer) :
    finishPR.eval (cons (encode (pack [2]) (postCode post)+1) (cons (pack [0,witnessCode a.wit,a.steps]) Fin.elim0)) =
      answerCode (finish (.iterator::post) a) := by
  exact finishRawEval (.iterator::post) a.wit a.steps

theorem retStepParity (n : Nat) (a : Answer) (k : K) :
    test stepRetPR n (shadowCode (.ret a k)) = shadowOption (sourceStep n (.ret a k)) := by
  cases k with
  | done =>
    simp [test,stepRetPR,dispatchRun,ds,fieldAll,shadowCode,node,PR.eval,cons,unpack_pack,casesOne,
      kCode,shadowOption,sourceStep]
  | arg x env p post k =>
    simp [test,stepRetPR,dispatchRun,ds,fieldAll,shadowCode,node,PR.eval,cons,unpack_pack,casesOne,
      kCode,shadowEvalPR,slotPR,zeroReceiptPR,mkPRRun,runInc,runTwo,packPRRun,numPRRun,
      slotZeroEval,shadowOption,sourceStep,postCode]
  | fn f p post k =>
    simp [test,stepRetPR,dispatchRun,ds,fieldAll,shadowCode,node,PR.eval,cons,unpack_pack,casesOne,
      kCode,answerCode,shadowCallPR,slotPR,zeroReceiptPR,mkPRRun,runInc,runTwo,packPRRun,
      slotZeroEval,shadowOption,sourceStep,postCode,receiptCode,consPR,runPair,finishCode]
    rfl
  | more total j f p r post k =>
    by_cases h : j<total
    · simp [test,stepRetPR,dispatchRun,ds,fieldAll,shadowCode,node,PR.eval,cons,unpack_pack,casesOne,
        kCode,answerCode,shadowCallPR,slotPR,mkPRRun,runInc,runTwo,packPRRun,numPRRun,runLt,runSub,runAdd,
        h,shadowOption,sourceStep,postCode,receiptCode,consPR,runPair,finishCode]
      rw [show (total-j)+(total-j)-1=2*(total-j)-1 by omega]
      rw [show appendPR.eval (cons (prefixCode p) (cons (pack [pack [0,2*(total-j)-1,pack [0,r.left,r.right]]]) Fin.elim0)) = prefixCode (slot p (2*(total-j)-1) r) from slotRawEval p _ r]
    · simp [test,stepRetPR,dispatchRun,ds,fieldAll,shadowCode,node,PR.eval,cons,unpack_pack,casesOne,
        kCode,answerCode,shadowRetPR,mkPRRun,runInc,runTwo,runLt,h,
        shadowOption,sourceStep,consPR,runPair,finishIterEndEval]


theorem appendPrefixEval (p q : Prefix) :
    appendPR.eval (cons (prefixCode p) (cons (prefixCode q) Fin.elim0)) = prefixCode (p++q) := by
  unfold prefixCode
  change test appendPR _ _ = _
  rw [appendPRCorrect,List.map_append]

theorem appendPostEval (p q : List Finish) :
    appendPR.eval (cons (postCode p) (cons (postCode q) Fin.elim0)) = postCode (p++q) := by
  unfold postCode
  change test appendPR _ _ = _
  rw [appendPRCorrect,List.map_append]

theorem wrapReturnEval (rs : List JoinReturn) :
    (mapAllPR wrapReturnPR).eval (cons (pack (rs.map joinReturnCode)) Fin.elim0) =
      postCode (rs.map Finish.joined) := wrapReturnRun rs

theorem slotRawFields (p : Prefix) (i : Nat) (r : Receipt) :
    appendPR.eval (cons (prefixCode p) (cons (pack [pack [0,i,pack [0,r.left,r.right]]]) Fin.elim0)) =
      prefixCode (slot p i r) := slotRawEval p i r

theorem finishNumEval (post : List Finish) (n : Nat) (x : Witness) :
    finishPR.eval (cons (postCode post) (cons (pack [0,pack [2,n,witnessCode x],1]) Fin.elim0)) =
      answerCode (finish post ⟨.iter n x,1⟩) :=
  finishRawEval post (.iter n x) 1

set_option linter.unusedSimpArgs false in
theorem callStepParity (n : Nat) (f x : Witness) (p : Prefix) (r : Receipt) (post : List Finish) (k : K) :
    test stepCallPR n (shadowCode (.call f x p r post k)) =
      shadowOption (sourceStep n (.call f x p r post k)) := by
  generalize eq : openCall f x.major r = o
  have hopen := openPRParity f x.major r
  rw [eq] at hopen
  have hopen' : openPR.eval (cons (witnessCode f) (cons (valueCode x.major) (cons (pack [0,r.left,r.right]) Fin.elim0))) =
      pack [0,witnessCode o.fn,valueCode x.major,receiptCode o.receipt,prefixCode o.suffix,pack (o.returns.map joinReturnCode)] := by
    simpa [receiptCode,openCode,node] using hopen
  cases hh : o.fn with
  | joined h i steps child =>
    exact False.elim (openCallNonjoin f x.major r _ _ _ _ (eq ▸ hh))
  | num i | clos b env | iter i fw =>
    simp [test,stepCallPR,dispatchRun,ds,fieldAll,shadowCode,node,PR.eval,cons,unpack_pack,casesOne,
      runThree,runOne,majorParity,hopen',hh,witnessCode,runTwo,appendPrefixEval,appendPostEval,wrapReturnRun,
      shadowRetPR,shadowEvalPR,answerPR,mkPRRun,runInc,runLt,runPair,consPR,envConsPR,slotPR,packPRRun,numPRRun,
      slotRawFields,finishNumEval,shadowOption,sourceStep,eq,kCode,answerCode,receiptCode,finishCode] <;> rfl

theorem shadowStepParity (n : Nat) (s : Shadow) :
    test shadowStepPR n (shadowCode s) = shadowOption (sourceStep n s) := by
  rw [shadowDispatch]
  cases s with
  | eval e env p post k => exact evalStepParity n e env p post k
  | call f x p r post k => exact callStepParity n f x p r post k
  | ret a k => exact retStepParity n a k

#print axioms shadowStepParity
#print axioms callStepParity
#print axioms retStepParity
#print axioms evalStepParity
end FiniteTrace.LazyNumeric
