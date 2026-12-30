import FiniteOrderCollapsing.Numeric.LazyNumeric
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.KB Aperture.Batch
open StructuralMajorant

def maxPR {k : Nat} (a b : PR k) : PR k := ltIf a b b a

theorem maxPRRun {k : Nat} (a b : PR k) (xs : Fin k → Nat) :
    (maxPR a b).eval xs = max (a.eval xs) (b.eval xs) := by
  rw [maxPR,runLt]
  split <;> omega

def widthStep : PR 2 :=
  let t := field 0 (.proj 0 : PR 2)
  let a := field 1 (.proj 0 : PR 2)
  let b := field 2 (.proj 0 : PR 2)
  eqIf t (numPR 0) (inc a)
    (eqIf t (numPR 1) (one pred (PRCourse.prev a))
      (eqIf t (numPR 2) (maxPR (PRCourse.prev a) (PRCourse.prev b)) .zero))

def widthPR := PRCourse.course widthStep

theorem widthStepRun (t : Nat) (fs : List Nat) (tab : Nat) :
    test widthStep (node t fs) tab =
    if t=0 then slotValue t fs 1+1
    else if t=1 then test (PRCourse.prev (field 1 (.proj 0))) (node t fs) tab-1
    else if t=2 then max (test (PRCourse.prev (field 1 (.proj 0))) (node t fs) tab) (test (PRCourse.prev (field 2 (.proj 0))) (node t fs) tab)
    else 0 := by
  unfold test
  simp only [widthStep,runEq,numPRRun,fieldEvalNode,List.getElem?_cons_zero,Option.getD_some,
    runInc,runOne,runPred,maxPRRun,slotValue]
  rfl

theorem widthPrev (t : Nat) (fs : List Nat) (i child : Nat)
    (hc : (t::fs)[i]? = some child) :
    test (PRCourse.prev (field i (.proj 0))) (node t fs) (pack (PRCourse.values widthStep (node t fs))) =
      unary widthPR child := by
  have hlt : child < node t fs := packChild _ _ (List.mem_of_getElem? hc)
  have hf := pureField t fs (pack (PRCourse.values widthStep (node t fs))) i
  rw [hc] at hf
  have he := PRCourse.prevCorrect widthStep (field i (.proj 0)) (node t fs) (by rw [hf]; exact hlt)
  rw [he,hf]
  rfl

theorem widthParity (e : Expr) : unary widthPR (exprCode e) = width e := by
  induction e with
  | var i =>
    have h := PRCourse.courseCorrect widthStep (node 0 [i])
    rw [widthStepRun] at h
    simpa [widthPR,exprCode,width,slotValue] using h
  | lam b ih =>
    have h := PRCourse.courseCorrect widthStep (node 1 [exprCode b])
    rw [widthStepRun] at h
    simp at h
    change unary widthPR (node 1 [exprCode b]) = _ at h
    rw [widthPrev 1 [exprCode b] 1 (exprCode b) rfl,ih] at h
    simpa [exprCode,width] using h
  | app f x ihf ihx =>
    have h := PRCourse.courseCorrect widthStep (node 2 [exprCode f,exprCode x])
    rw [widthStepRun] at h
    simp at h
    change unary widthPR (node 2 [exprCode f,exprCode x]) = _ at h
    rw [widthPrev 2 [exprCode f,exprCode x] 1 (exprCode f) rfl,
      widthPrev 2 [exprCode f,exprCode x] 2 (exprCode x) rfl,ihf,ihx] at h
    simpa [exprCode,width] using h
  | draw =>
    have h := PRCourse.courseCorrect widthStep (node 3 [])
    rw [widthStepRun] at h
    simp at h
    change unary widthPR (node 3 []) = 0 at h
    exact h

/-- A bounded reverse-prefix accumulation on an already packed list. -/
def scanStep : PR 1 :=
  let rest := one first (.proj 0)
  let acc := one second (.proj 0)
  chooseZero rest (.proj 0) (pair (tl rest) (inc (pair (hd rest) acc)))

theorem scanStepRun (p a : Word) :
    unary scanStep (encode (pack p) (pack a)) =
    match p with
    | [] => encode (pack []) (pack a)
    | x::ps => encode (pack ps) (pack (x::a)) := by
  unfold unary
  cases p <;> simp [scanStep,runChoose,runPair,runOne,runFirst,runSecond,runHd,runTl,
    runInc,PR.eval,cons,pack,decoded]

theorem scanCorrect (n : Nat) (p a : Word) :
    test (iterate scanStep) n (encode (pack p) (pack a)) =
      encode (pack (p.drop n)) (pack ((p.take n).reverse ++ a)) := by
  rw [runIterate]
  induction n generalizing p a with
  | zero => simp [loop]
  | succ n ih =>
    rw [loopStep,scanStepRun]
    cases p with
    | nil => simp [frozen (scanStepRun [] a)]
    | cons x p =>
      rw [ih]
      simp [List.reverse_cons,List.append_assoc]

def takePR : PR 2 :=
  let n : PR 2 := .proj 0
  let w : PR 2 := .proj 1
  let acc := one second (two (iterate scanStep) n (pair w .zero))
  one second (two (iterate scanStep) n (pair acc .zero))

theorem takePRCorrect (n : Nat) (w : Word) :
    test takePR n (pack w) = pack (w.take n) := by
  unfold takePR test
  rw [runOne,runTwo,runPair,runOne,runTwo,runPair]
  change unary second (Aperture.Bridge.test (iterate scanStep) n
    (encode (unary second (Aperture.Bridge.test (iterate scanStep) n (encode (pack w) (pack [])))) (pack []))) = _
  simp only [scanCorrect,runSecond,decoded,List.append_nil]
  have h : (w.take n).reverse.length ≤ n := by simp; omega
  rw [List.take_of_length_le h,List.reverse_reverse]

theorem valuesPack (vs : List Value) :
    valuesCode vs = pack (vs.map valueCode) := by
  induction vs <;> simp_all [valuesCode,pack]

theorem valuesTake (n : Nat) (vs : List Value) :
    test takePR n (valuesCode vs) = valuesCode (vs.take n) := by
  rw [valuesPack,takePRCorrect,valuesPack,List.map_take]

#print axioms widthParity
#print axioms takePRCorrect
#print axioms valuesTake
end FiniteTrace.LazyNumeric
