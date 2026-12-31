import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralIndexDefs
import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralNumericLegal
set_option autoImplicit false
namespace ClassicalBuchholz.GeneralNumeric
open Aperture.Bridge Aperture.Code Aperture.Batch
open ParameterFreeReaders.Buchholz (code uncode uncode_code code_uncode)
open scoped Classical

theorem padEval (cmp : PR 2) (valid : PR 1) (a b : Nat) :
    test (pad cmp valid) a b=
      if unary valid a=1 then (if unary valid b=1 then test cmp a b else 0)
      else if unary valid b=1 then 1 else if a<b then 1 else 0 := by
  unfold test pad
  simp only [runEq,runOne,runInc,runLt]
  rfl

theorem rawCountableEval (bottom n : Nat) :
    unary (rawCountable bottom) n =
      if n=0 then 1 else if (decode (n-1)).1=bottom then 1 else 0 := by
  unfold unary rawCountable
  simp only [runChoose,runInc,runEq,runOne,runFirst,runPred,runConstant]
  rfl

theorem collapsedValidEval (cmp : PR 2) (valid : PR 1) (bottom n : Nat) :
    unary (collapsedValid cmp valid bottom) n=
      if n=0 then 1 else
      if unary (legalPR cmp valid) (n-1)=1 then unary (rawCountable bottom) (n-1) else 0 := by
  unfold unary collapsedValid
  simp only [runChoose,runInc,runEq,runOne,runPred]
  rfl

theorem collapsedRawCmpEval (cmp : PR 2) (a b : Nat) :
    test (collapsedRawCmp cmp) a b =
      if a=0 then 0 else if b=0 then 1 else test (comparePR cmp) (a-1) (b-1) := by
  unfold test collapsedRawCmp
  simp only [runChoose,runInc,runTwo,runOne,runPred]
  rfl

theorem prependValidEval (valid : PR 1) (bottom n : Nat) :
    unary (prependValid valid bottom) n =
      let (i,a) := decode n
      if i=0 then (if a≤1 then 1 else 0)
      else if i=1 then if a=bottom then 0 else unary valid a
      else 0 := by
  unfold unary prependValid
  simp only [runChoose,runLt,runEq,runInc,runOne,runFirst,runSecond,runConstant]
  simp only [Nat.lt_succ_iff]
  rfl

theorem prependRawCmpEval (cmp : PR 2) (a b : Nat) :
    test (prependRawCmp cmp) a b =
      let (i,x) := decode a
      let (j,y) := decode b
      if i<j then 1 else if i=j then if i=0 then if x<y then 1 else 0
      else test cmp x y else 0 := by
  unfold test prependRawCmp
  simp only [runLt,runEq,runChoose,runInc,runOne,runFirst,runSecond,runTwo]
  rfl

theorem prependSwapEval (n : Nat) :
    unary prependSwap n =
      if n=0 then encode 1 0 else if n=encode 1 0 then 0 else n := by
  unfold unary prependSwap
  simp only [runChoose,runEq,runConstant]
  rfl

theorem prependSwapInvolutive : Function.Involutive (unary prependSwap) := by
  intro n
  have e : encode 1 0≠0 := by decide
  by_cases h : n=0
  · subst n; simp [prependSwapEval,e]
  · by_cases g : n=encode 1 0
    · simp [prependSwapEval,g,e]
    · simp [prependSwapEval,h,g]

theorem prependTopValidEval (valid : PR 1) (bottom n : Nat) :
    unary (prependTopValid valid bottom) n=unary (prependValid valid bottom) (unary prependSwap n) := by
  unfold unary prependTopValid
  simp only [runOne]
  rfl

theorem omegaValidEval (n : Nat) :
    unary omegaValid n=
      if n=0 then 1 else
        let (i,a) := decode (n-1)
        if a≤1 then if i=0 then 1 else if a=0 then 0 else 1 else 0 := by
  unfold unary omegaValid
  simp only [runChoose,runLt,runInc,runOne,runFirst,runSecond,runPred]
  simp only [Nat.lt_succ_iff]
  rfl

theorem omegaRawCmpEval (a b : Nat) :
    test omegaRawCmp a b =
      if a=0 then 0 else if b=0 then 1 else
      let (i,x) := decode (a-1)
      let (j,y) := decode (b-1)
      if i<j then 1 else if i=j then if x<y then 1 else 0 else 0 := by
  unfold test omegaRawCmp
  simp only [runChoose,runLt,runEq,runInc,runOne,runFirst,runSecond,runPred]
  rfl

#print axioms padEval
#print axioms prependSwapInvolutive
#print axioms omegaRawCmpEval
end ClassicalBuchholz.GeneralNumeric
