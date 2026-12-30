import FiniteOrderCollapsing.Structural.StructuralMajorant
import ArithmeticCoding.Word
namespace FiniteTrace.LazyPRCompare
open Aperture.Bridge Aperture.Batch Aperture.Code Aperture.KB

def strictPrefix : List Nat → List Nat → Bool
  | a::as,b::bs => if a<b then true else if a=b then strictPrefix as bs else false
  | _,_ => false

theorem strictPrefixIff (p q : List Nat) :
    strictPrefix p q = true ↔ ∀ a b, StructuralMajorant.pathCmp (p++a) (q++b) = .lt := by
  induction p generalizing q with
  | nil =>
    constructor
    · cases q <;> simp [strictPrefix]
    · intro h
      have e := h q []
      simp only [List.nil_append,List.append_nil] at e
      have ee := (StructuralMajorant.pathCmpEq q q).mpr rfl
      rw [ee] at e
      contradiction
  | cons x p ih =>
    cases q with
    | nil =>
      constructor
      · simp [strictPrefix]
      · intro h
        have e := h [] (x::p)
        simp only [List.append_nil,List.nil_append] at e
        rw [(StructuralMajorant.pathCmpEq _ _).mpr rfl] at e
        contradiction
    | cons y q =>
      rcases Nat.lt_trichotomy x y with h|h|h
      · simp [strictPrefix,h,StructuralMajorant.pathCmp,Nat.compare_eq_lt.mpr h]
      · subst y; simpa [strictPrefix,StructuralMajorant.pathCmp] using ih q
      · have hn : ¬ x<y := by omega
        have hne : x≠y := by omega
        simp [strictPrefix,hn,hne,StructuralMajorant.pathCmp,Nat.compare_eq_gt.mpr h]

-- State = pair(status,pair(left,right)); status 0 is pending, 1 means
-- the first distinct left digit is smaller; 2 means exhausted or larger.
def initial (l r : Nat) : Nat := encode 0 (encode l r)
def result (status : Nat) : Nat := encode status 0

def comparisonStep : PR 1 :=
  let st := one first (.proj 0)
  let fields := one second (.proj 0)
  let l := one first fields
  let r := one second fields
  let done1 := pair (inc .zero) .zero
  let done2 := pair (inc (inc .zero)) .zero
  chooseZero st
    (chooseZero l done2
      (chooseZero r done2
        (ltIf (hd l) (hd r) done1
          (eqIf (hd l) (hd r) (pair .zero (pair (tl l) (tl r))) done2))))
    (.proj 0)

theorem comparisonStepEq (p q : Word) :
    unary comparisonStep (initial (pack p) (pack q)) =
    match p,q with
    | a::ps,b::qs => if a<b then result 1 else if a=b then initial (pack ps) (pack qs) else result 2
    | _,_ => result 2 := by
  unfold unary
  cases p <;> cases q <;>
    simp [comparisonStep,runChoose,runEq,runLt,runPair,runOne,runFirst,runSecond,runHd,runTl,
      runInc,PR.eval,cons,initial,result,pack,decoded]

theorem comparisonFrozen (status : Nat) (h : status ≠ 0) :
    unary comparisonStep (result status) = result status := by
  unfold unary
  simp [comparisonStep,runChoose,runOne,runFirst,PR.eval,cons,result,decoded,h]

def resultOf (p q : Word) : Nat := if strictPrefix p q then result 1 else result 2

theorem loopCorrect (p q : Word) (fuel : Nat) (h : p.length+1≤fuel) :
    loop (unary comparisonStep) fuel (initial (pack p) (pack q)) = resultOf p q := by
  induction p generalizing q fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [loopStep,comparisonStepEq]
      cases q <;> exact frozen (comparisonFrozen 2 (by decide)) fuel
  | cons a p ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [loopStep,comparisonStepEq]
      cases q with
      | nil => exact frozen (comparisonFrozen 2 (by decide)) fuel
      | cons b q =>
        by_cases hl : a<b
        · simp [hl,resultOf,strictPrefix,frozen (comparisonFrozen 1 (by decide))]
        · by_cases he : a=b
          · simpa [hl,he,resultOf,strictPrefix] using ih q fuel (by simp at h; omega)
          · simp [hl,he,resultOf,strictPrefix,frozen (comparisonFrozen 2 (by decide))]

theorem packLengthLe (p : Word) : p.length ≤ pack p := by
  induction p with
  | nil => simp [pack]
  | cons a p ih =>
    simp [pack,encode]
    omega

def belowPR : PR 2 :=
  let l : PR 2 := .proj 0
  let r : PR 2 := .proj 1
  let ini := pair .zero (pair l r)
  let fuel := inc (add l r)
  eqIf (one first (two (iterate comparisonStep) fuel ini)) (inc .zero) (inc .zero) .zero

theorem belowPRCorrect (p q : Word) :
    test belowPR (pack p) (pack q) = (if strictPrefix p q then 1 else 0) := by
  unfold belowPR test
  rw [runEq,runOne,runTwo,runInc,runAdd,runPair,runPair,runFirst]
  simp only [PR.eval,cons,Fin.cases_zero,runInc]
  change (if (decode (Aperture.Bridge.test (iterate comparisonStep) (pack p+pack q+1)
      (initial (pack p) (pack q)))).1 = 1 then 1 else 0) = _
  rw [runIterate,loopCorrect p q _ (by have h := packLengthLe p; omega)]
  unfold resultOf
  split <;> simp [result,decoded]

#print axioms strictPrefixIff
#print axioms belowPRCorrect
end FiniteTrace.LazyPRCompare
