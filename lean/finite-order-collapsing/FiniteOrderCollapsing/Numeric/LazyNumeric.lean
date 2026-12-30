import FiniteOrderCollapsing.Lazy.LazyMajorant
import ArithmeticCoding.PRCourse
namespace FiniteTrace.LazyNumeric
open StructuralMajorant
open Aperture.KB Aperture.Batch Aperture.Bridge Aperture.Code

def node (t : Nat) (xs : List Nat) : Nat := pack (t::xs)

def exprCode : Expr → Nat
  | .var i => node 0 [i]
  | .lam b => node 1 [exprCode b]
  | .app f x => node 2 [exprCode f,exprCode x]
  | .draw => node 3 []

mutual
  def valueCode : Value → Nat
    | .clos b env => node 0 [exprCode b,valuesCode env]
    | .num n => node 1 [n]
    | .iter n f => node 2 [n,valueCode f]
    | .join h => node 3 [familyCode h]
  termination_by v => sizeOf v
  def valuesCode : List Value → Nat
    | [] => 0
    | v::vs => encode (valueCode v) (valuesCode vs)+1
  termination_by vs => sizeOf vs
  def familyCode : Family → Nat
    | .allNumerals => node 0 []
    | .applyResults h x => node 1 [familyCode h,valueCode x]
  termination_by h => sizeOf h
end

open LazyMajorant

mutual
  def witnessCode : Witness → Nat
    | .num n => node 0 [n]
    | .clos b env => node 1 [exprCode (emit b),envCode env]
    | .iter n f => node 2 [n,witnessCode f]
    | .joined h i steps child => node 3 [familyCode h,i,steps,witnessCode child]
  def envCode : EnvW → Nat
    | .nil => node 4 []
    | .cons w env => node 5 [witnessCode w,envCode env]
end

def numPR {k : Nat} : Nat → PR k
  | 0 => .zero
  | n+1 => inc (numPR n)

theorem numPRRun {k : Nat} (n : Nat) (xs : Fin k → Nat) : (numPR n).eval xs = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [numPR,runInc,ih]

def packPR {k : Nat} : List (PR k) → PR k
  | [] => .zero
  | x::xs => inc (pair x (packPR xs))

theorem packPRRun {k : Nat} (p : List (PR k)) (xs : Fin k → Nat) :
    (packPR p).eval xs = pack (p.map (fun f => f.eval xs)) := by
  induction p with
  | nil => rfl
  | cons f p ih => simp [packPR,pack,runInc,runPair,ih]

def mkPR {k : Nat} (t : Nat) (xs : List (PR k)) : PR k := packPR (numPR t::xs)

theorem mkPRRun {k : Nat} (t : Nat) (p : List (PR k)) (xs : Fin k → Nat) :
    (mkPR t p).eval xs = node t (p.map (fun f => f.eval xs)) := by
  simp [mkPR,packPRRun,numPRRun,node]

def field {k : Nat} (i : Nat) (code : PR k) : PR k :=
  hd (two (iterate tails) (numPR i) code)

theorem headPacked (w : Word) : (decode (pack w - 1)).1 = w.headD 0 := by
  cases w <;> simp [pack,decode,decoded]

theorem headEq (w : Word) : w.headD 0 = (w[0]?).getD 0 := by cases w <;> rfl

theorem fieldRun {k : Nat} (i : Nat) (code : PR k) (xs : Fin k → Nat) (w : Word)
    (h : code.eval xs = pack w) : (field i code).eval xs = (w[i]?).getD 0 := by
  rw [field,runHd,runTwo,numPRRun,h,dropCode,headPacked,headEq,List.getElem?_drop,Nat.add_zero]

theorem triBig (n : Nat) : n ≤ tri n := by
  induction n <;> simp_all [tri] <;> omega

theorem encodeBig (i j : Nat) : i≤encode i j ∧ j≤encode i j := by
  have h := triBig (i+j)
  unfold encode
  omega

theorem packChild (l : Word) (i : Nat) (h : i ∈ l) : i < pack l := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    have hbig := encodeBig x (pack xs)
    simp only [List.mem_cons] at h
    rcases h with rfl|h <;> simp only [pack]
    · omega
    · have hp := ih h; omega

def majorStep : PR 2 :=
  let code : PR 2 := .proj 0
  let t := field 0 code
  let a := field 1 code
  let b := field 2 code
  eqIf t (numPR 0) (mkPR 1 [a])
    (eqIf t (numPR 1) (mkPR 0 [a,PRCourse.prev b])
      (eqIf t (numPR 2) (mkPR 2 [a,PRCourse.prev b])
        (eqIf t (numPR 3) (mkPR 3 [a])
          (eqIf t (numPR 4) .zero
            (eqIf t (numPR 5) (inc (pair (PRCourse.prev a) (PRCourse.prev b))) .zero)))))

def majorPR := PRCourse.course majorStep

theorem pureField (t : Nat) (fs : List Nat) (n : Nat) (i : Nat) :
    test (field i (.proj 0)) (node t fs) n = ((t::fs)[i]?).getD 0 := by
  unfold test
  exact fieldRun i _ _ _ rfl

theorem majorEq0 (n : Nat) :
    unary majorPR (node 0 [n]) = node 1 [n] := by
  unfold majorPR
  rw [PRCourse.courseCorrect]
  unfold majorStep
  simp only [test,runEq,numPRRun]
  change (if test (field 0 (.proj 0)) (node 0 [n]) _ = 0 then _ else _) = _
  rw [pureField]
  simp only [List.getElem?_cons_zero,Option.getD_some,ite_true,mkPRRun,List.map_cons,List.map_nil]
  change node 1 [test (field 1 (.proj 0)) (node 0 [n]) _] = _
  rw [pureField]
  rfl


theorem fieldEvalNode (t : Nat) (fs : List Nat) (n i : Nat) :
    (field i (.proj 0)).eval (cons (node t fs) (cons n Fin.elim0)) = ((t::fs)[i]?).getD 0 :=
  pureField t fs n i

theorem prevFieldEval (t : Nat) (fs : List Nat) (i child : Nat)
    (hc : (t::fs)[i]? = some child) :
    (PRCourse.prev (field i (.proj 0))).eval
      (cons (node t fs) (cons (pack (PRCourse.values majorStep (node t fs))) Fin.elim0)) =
        unary majorPR child := by
  have hlt : child < node t fs := packChild _ _ (List.mem_of_getElem? hc)
  have hf := fieldEvalNode t fs (pack (PRCourse.values majorStep (node t fs))) i
  rw [hc] at hf
  have eq := PRCourse.prevCorrect majorStep (field i (.proj 0)) (node t fs) (by change _ < _; rw [show test (field i (.proj 0)) (node t fs) _ = child from hf]; exact hlt)
  change test (PRCourse.prev (field i (.proj 0))) (node t fs) _ = _
  rw [eq]
  change unary (PRCourse.course majorStep) ((field i (.proj 0)).eval _) = _
  rw [hf]
  rfl


def slotValue (t : Nat) (fs : List Nat) (i : Nat) := ((t::fs)[i]?).getD 0

theorem majorStepRun (t : Nat) (fs : List Nat) (tab : Nat) :
    test majorStep (node t fs) tab =
    if t=0 then node 1 [slotValue t fs 1]
    else if t=1 then node 0 [slotValue t fs 1,test (PRCourse.prev (field 2 (.proj 0))) (node t fs) tab]
    else if t=2 then node 2 [slotValue t fs 1,test (PRCourse.prev (field 2 (.proj 0))) (node t fs) tab]
    else if t=3 then node 3 [slotValue t fs 1]
    else if t=4 then 0
    else if t=5 then encode (test (PRCourse.prev (field 1 (.proj 0))) (node t fs) tab) (test (PRCourse.prev (field 2 (.proj 0))) (node t fs) tab)+1
    else 0 := by
  unfold test
  simp only [majorStep,runEq,numPRRun,fieldEvalNode,List.getElem?_cons_zero,Option.getD_some,
    mkPRRun,List.map_cons,List.map_nil,runInc,runPair,slotValue]
  rfl

theorem majorEq1 (b env : Nat) :
    unary majorPR (node 1 [b,env]) = node 0 [b,unary majorPR env] := by
  have h := PRCourse.courseCorrect majorStep (node 1 [b,env])
  rw [majorStepRun] at h
  simp [slotValue] at h
  change unary majorPR (node 1 [b,env]) = _ at h
  rw [h]
  change node 0 [b,(PRCourse.prev (field 2 (.proj 0))).eval _] = _
  rw [prevFieldEval 1 [b,env] 2 env rfl]

theorem majorEq2 (n f : Nat) :
    unary majorPR (node 2 [n,f]) = node 2 [n,unary majorPR f] := by
  have h := PRCourse.courseCorrect majorStep (node 2 [n,f])
  rw [majorStepRun] at h
  simp [slotValue] at h
  change unary majorPR (node 2 [n,f]) = _ at h
  rw [h]
  change node 2 [n,(PRCourse.prev (field 2 (.proj 0))).eval _] = _
  rw [prevFieldEval 2 [n,f] 2 f rfl]

theorem majorEq3 (h i steps child : Nat) :
    unary majorPR (node 3 [h,i,steps,child]) = node 3 [h] := by
  have he := PRCourse.courseCorrect majorStep (node 3 [h,i,steps,child])
  rw [majorStepRun] at he
  simpa [majorPR,slotValue] using he

theorem majorEq4 : unary majorPR (node 4 []) = 0 := by
  have he := PRCourse.courseCorrect majorStep (node 4 [])
  rw [majorStepRun] at he
  simp at he
  change unary majorPR (node 4 []) = 0 at he
  exact he

theorem majorEq5 (w env : Nat) :
    unary majorPR (node 5 [w,env]) = encode (unary majorPR w) (unary majorPR env)+1 := by
  have h := PRCourse.courseCorrect majorStep (node 5 [w,env])
  rw [majorStepRun] at h
  simp at h
  change unary majorPR (node 5 [w,env]) = _ at h
  rw [h]
  change encode ((PRCourse.prev (field 1 (.proj 0))).eval _) ((PRCourse.prev (field 2 (.proj 0))).eval _)+1 = _
  rw [prevFieldEval 5 [w,env] 1 w rfl,prevFieldEval 5 [w,env] 2 env rfl]

theorem majorParity (w : Witness) :
    unary majorPR (witnessCode w) = valueCode w.major := by
  induction w using Witness.rec
      (motive_2 := fun env => unary majorPR (envCode env) = valuesCode env.majors) with
  | num n => simpa [witnessCode,Witness.major,valueCode] using majorEq0 n
  | clos b env ih =>
    rw [witnessCode,majorEq1,ih,Witness.major,valueCode]
  | iter n f ih =>
    rw [witnessCode,majorEq2,ih,Witness.major,valueCode]
  | joined h i steps child ih => simpa [witnessCode,Witness.major,valueCode] using majorEq3 (familyCode h) i steps (witnessCode child)
  | nil => simpa [envCode,EnvW.majors,valuesCode] using majorEq4
  | cons w env ih ie =>
    rw [envCode,majorEq5,ih,ie,EnvW.majors,valuesCode]

#print axioms majorParity
end FiniteTrace.LazyNumeric

