import FiniteOrderCollapsing.Numeric.LazyBackwardNumeric
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.KB Aperture.Batch
open LazyMajorant
open StructuralMajorant (Expr Value Family)

def bitAnd {k : Nat} (a b : PR k) := chooseZero a .zero b
theorem bitAndRun {k : Nat} (a b : PR k) (xs : Fin k → Nat) :
    (bitAnd a b).eval xs=if a.eval xs=0 then 0 else b.eval xs := runChoose a .zero b xs

def bitEq {k : Nat} (a b : PR k) := eqIf a b (numPR 1) .zero
def bitLe {k : Nat} (a b : PR k) := chooseZero (sub a b) (numPR 1) .zero
theorem bitEqRun {k : Nat} (a b : PR k) (xs : Fin k → Nat) :
    (bitEq a b).eval xs=if a.eval xs=b.eval xs then 1 else 0 := by simp [bitEq,runEq,numPRRun,zeroEval]
theorem bitLeRun {k : Nat} (a b : PR k) (xs : Fin k → Nat) :
    (bitLe a b).eval xs=if a.eval xs≤b.eval xs then 1 else 0 := by simp [bitLe,runChoose,runSub,numPRRun,zeroEval,Nat.sub_eq_zero_iff_le]

def lengthStepPR : PR 1 :=
  let p := one first (.proj 0)
  let n := one second (.proj 0)
  chooseZero p (.proj 0) (pair (tl p) (inc n))
theorem lengthStepParity (p : Word) (n : Nat) :
    unary lengthStepPR (encode (pack p) n) =
      match p with | [] => encode 0 n | _::p => encode (pack p) (n+1) := by
  unfold unary lengthStepPR
  rw [runChoose,runPair,runOne,runFirst]
  have hp : (one first (.proj 0 : PR 1)).eval (cons (encode (pack p) n) Fin.elim0)=pack p := by
    rw [runOne,runFirst,proj0Eval,decoded]
  have hn : (one second (.proj 0 : PR 1)).eval (cons (encode (pack p) n) Fin.elim0)=n := by
    rw [runOne,runSecond,proj0Eval,decoded]
  rw [proj0Eval,decoded,runTl,hp,runInc,hn]
  cases p with
  | nil => rfl
  | cons a p => simp [packedPositive,packedTail]
def lengthPR : PR 1 :=
  let p : PR 1 := .proj 0
  one second (two (iterate lengthStepPR) p (pair p .zero))
theorem lengthLoop (p : Word) (n k : Nat) (h : p.length≤k) :
    loop (unary lengthStepPR) k (encode (pack p) n)=encode 0 (n+p.length) := by
  induction p generalizing n k with
  | nil =>
    simpa using frozen (lengthStepParity [] n) k
  | cons a p ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      rw [loopStep,lengthStepParity,ih _ _ (by simp at h;omega)]
      congr 1
      simp
      omega
theorem lengthParity (p : Word) : unary lengthPR (pack p)=p.length := by
  unfold lengthPR unary
  rw [runOne,runTwo,runPair]
  change unary second (Aperture.Bridge.test (iterate lengthStepPR) (pack p) (encode (pack p) 0))=_
  rw [runIterate,lengthLoop p 0 _ (lengthPackLe p),runSecond,decoded,Nat.zero_add]

def witnessValidStep : PR 2 :=
  let c : PR 2 := .proj 0
  let a := field 1 c
  let b := field 2 c
  let h := field 3 c
  let child := field 4 c
  dispatch (field 0 c) 0 [
    numPR 1,
    bitAnd (PRCourse.prev b) (bitEq (one lengthPR (one majorPR b)) (one pred (one widthPR a))),
    PRCourse.prev b,
    bitAnd (PRCourse.prev child)
      (bitEq (two verifyPR h (mkPR 5 [a,b])) (inc (one majorPR child))),
    numPR 1,
    bitAnd (PRCourse.prev a) (PRCourse.prev b)]

def witnessValidPR := PRCourse.course witnessValidStep

theorem witnessStepPrev (t : Nat) (fs : List Nat) (i child : Nat)
    (hc : (t::fs)[i]? = some child) :
    test (PRCourse.prev (field i (.proj 0))) (node t fs) (pack (PRCourse.values witnessValidStep (node t fs))) =
      unary witnessValidPR child := by
  have hlt : child < node t fs := packChild _ _ (List.mem_of_getElem? hc)
  have hf := pureField t fs (pack (PRCourse.values witnessValidStep (node t fs))) i
  rw [hc] at hf
  have h := PRCourse.prevCorrect witnessValidStep (field i (.proj 0)) (node t fs) (by rw [hf]; exact hlt)
  rw [h,hf]
  rfl

theorem witnessEq0 (n : Nat) : unary witnessValidPR (node 0 [n])=1 := by
  unfold witnessValidPR
  rw [PRCourse.courseCorrect]
  simp only [test,witnessValidStep,dispatchRun,fieldAll,proj0Eval,node,unpack_pack,List.getElem?_cons_zero,Option.getD_some,
    Nat.zero_le,ite_true,Nat.sub_zero,List.map_cons,List.map_nil,numPRRun]

theorem witnessEq4 : unary witnessValidPR (node 4 [])=1 := by
  unfold witnessValidPR
  rw [PRCourse.courseCorrect]
  simp only [test,witnessValidStep,dispatchRun,fieldAll,proj0Eval,node,unpack_pack,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.getD_some,Nat.zero_le,ite_true,Nat.sub_zero,List.map_cons,List.map_nil,numPRRun]

theorem witnessStepSelect (t : Nat) (fs : List Nat) (tab : Nat) :
    test witnessValidStep (node t fs) tab =
      (([numPR 1,
        bitAnd (PRCourse.prev (field 2 (.proj 0)))
          (bitEq (one lengthPR (one majorPR (field 2 (.proj 0)))) (one pred (one widthPR (field 1 (.proj 0))))),
        PRCourse.prev (field 2 (.proj 0)),
        bitAnd (PRCourse.prev (field 4 (.proj 0)))
          (bitEq (two verifyPR (field 3 (.proj 0)) (mkPR 5 [field 1 (.proj 0),field 2 (.proj 0)]))
            (inc (one majorPR (field 4 (.proj 0))))),
        numPR 1,bitAnd (PRCourse.prev (field 1 (.proj 0))) (PRCourse.prev (field 2 (.proj 0)))].map
         (fun f => test f (node t fs) tab))[t]?).getD 0 := by
  unfold witnessValidStep test
  rw [dispatchRun]
  simp only [fieldAll,proj0Eval,node,unpack_pack,List.getElem?_cons_zero,Option.getD_some,Nat.zero_le,ite_true,Nat.sub_zero]

theorem witnessEq1 (e env : Nat)
    (hv : unary witnessValidPR env=1)
    (hl : unary lengthPR (unary majorPR env)=unary widthPR e-1) :
    unary witnessValidPR (node 1 [e,env])=1 := by
  unfold witnessValidPR at ⊢
  rw [PRCourse.courseCorrect,witnessStepSelect]
  simp only [List.map_cons,List.map_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  unfold test
  rw [bitAndRun,bitEqRun,runOne,runOne,runOne,runPred,runOne]
  have he : (field 1 (.proj 0 : PR 2)).eval (cons (node 1 [e,env]) (cons (pack (PRCourse.values witnessValidStep (node 1 [e,env]))) Fin.elim0))=e := by
    simp [fieldAll,proj0Eval,node,unpack_pack]
  have hf : (field 2 (.proj 0 : PR 2)).eval (cons (node 1 [e,env]) (cons (pack (PRCourse.values witnessValidStep (node 1 [e,env]))) Fin.elim0))=env := by
    simp [fieldAll,proj0Eval,node,unpack_pack]
  rw [he,hf]
  change (if test (PRCourse.prev (field 2 (.proj 0))) (node 1 [e,env]) _=0 then 0 else
    if unary lengthPR (unary majorPR env)=unary widthPR e-1 then 1 else 0)=1
  rw [witnessStepPrev 1 [e,env] 2 env rfl,hv,hl]
  simp

theorem witnessEq2 (n f : Nat) (hv : unary witnessValidPR f=1) :
    unary witnessValidPR (node 2 [n,f])=1 := by
  unfold witnessValidPR at ⊢
  rw [PRCourse.courseCorrect,witnessStepSelect]
  simp only [List.map_cons,List.map_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  exact (witnessStepPrev 2 [n,f] 2 f rfl).trans hv

theorem witnessEq3 (h i steps child : Nat) (hv : unary witnessValidPR child=1)
    (hr : test verifyPR steps (node 5 [h,i])=unary majorPR child+1) :
    unary witnessValidPR (node 3 [h,i,steps,child])=1 := by
  unfold witnessValidPR at ⊢
  rw [PRCourse.courseCorrect,witnessStepSelect]
  simp only [List.map_cons,List.map_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  unfold test
  rw [bitAndRun,bitEqRun,runTwo,runInc,runOne,mkPRRun]
  simp only [List.map_cons,List.map_nil]
  have hp (j x : Nat) (hx : ([3,h,i,steps,child] : Word)[j]?=some x) :
      (field j (.proj 0 : PR 2)).eval (cons (node 3 [h,i,steps,child]) (cons (pack (PRCourse.values witnessValidStep (node 3 [h,i,steps,child]))) Fin.elim0))=x := by
    rw [fieldAll,proj0Eval]
    simp [node,unpack_pack,hx]
  rw [hp 1 h rfl,hp 2 i rfl,hp 3 steps rfl,hp 4 child rfl]
  change (if test (PRCourse.prev (field 4 (.proj 0))) (node 3 [h,i,steps,child]) _=0 then 0 else
    if test verifyPR steps (node 5 [h,i])=unary majorPR child+1 then 1 else 0)=1
  rw [witnessStepPrev 3 [h,i,steps,child] 4 child rfl,hv,hr]
  simp

theorem witnessEq5 (w env : Nat) (hw : unary witnessValidPR w=1) (he : unary witnessValidPR env=1) :
    unary witnessValidPR (node 5 [w,env])=1 := by
  unfold witnessValidPR at ⊢
  rw [PRCourse.courseCorrect,witnessStepSelect]
  simp only [List.map_cons,List.map_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  unfold test
  rw [bitAndRun]
  change (if test (PRCourse.prev (field 1 (.proj 0))) (node 5 [w,env]) _=0 then 0 else
    test (PRCourse.prev (field 2 (.proj 0))) (node 5 [w,env]) _)=1
  rw [witnessStepPrev 5 [w,env] 1 w rfl,witnessStepPrev 5 [w,env] 2 env rfl,hw,he]
  simp

theorem majorEnvParity (env : EnvW) : unary majorPR (envCode env)=valuesCode env.majors := by
  induction env using EnvW.rec (motive_1 := fun _ => True) with
  | nil => simpa [envCode,EnvW.majors,valuesCode] using majorEq4
  | cons w env _ ih => rw [envCode,majorEq5,majorParity,ih,EnvW.majors,valuesCode]
  | num | clos | iter | joined => trivial

theorem witnessValidAccept (w : Witness) (hw : w.valid) :
    unary witnessValidPR (witnessCode w)=1 := by
  induction w using Witness.rec (motive_2 := fun env => env.valid → unary witnessValidPR (envCode env)=1) with
  | num n => exact witnessEq0 n
  | clos b env ih =>
    have hv := ih hw.1
    have he : unary lengthPR (unary majorPR (envCode env))=unary widthPR (exprCode (StructuralMajorant.emit b))-1 := by
      rw [majorEnvParity,valuesPack,lengthParity,List.length_map,widthParity,hw.2]
    exact witnessEq1 _ _ hv he
  | iter n w ih => exact witnessEq2 _ _ (ih hw)
  | joined h i steps child ih =>
    have hv := ih hw.2
    have hr := (verifyPRParity steps (.member h i)).trans (congrArg valueOptionCode hw.1)
    change test verifyPR steps (node 5 [familyCode h,i])=valueCode child.major+1 at hr
    rw [←majorParity] at hr
    exact witnessEq3 _ _ _ _ hv hr
  | nil => exact witnessEq4
  | cons w env ihw ihe => rename_i h; exact witnessEq5 _ _ (ihw h.1) (ihe h.2)

theorem envValidAccept (env : EnvW) (h : env.valid) : unary witnessValidPR (envCode env)=1 := by
  induction env using EnvW.rec (motive_1 := fun _ => True) with
  | nil => exact witnessEq4
  | cons w env _ ih => exact witnessEq5 _ _ (witnessValidAccept w h.1) (ih h.2)
  | num | clos | iter | joined => trivial

#print axioms envValidAccept
#print axioms witnessValidAccept
#print axioms lengthParity
#print axioms witnessEq0
end FiniteTrace.LazyNumeric

