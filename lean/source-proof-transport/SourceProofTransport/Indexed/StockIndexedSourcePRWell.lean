import SourceProofTransport.Indexed.StockIndexedSourcePRScope

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedSourcePRWell
open Aperture.Bridge Aperture.Code Aperture.Batch
open Z3Source
open StockIndexedUnifiedPRScaffold (vec)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRTableAt (three run3 runThree)
open StockIndexedUnifiedPRRawRoles (lenPR lenExact)
open StockIndexedSourceScopeDemand (formula finiteExact)
open StockIndexedSourcePRScope (coord formPR formFromWord)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (form)

def depthTestStep : PR 4 :=
  let good := PR.proj 0
  let j := PR.proj 1
  let A := PR.proj 2
  let c := PR.proj 3
  let demand := two formPR A (inc (inc j))
  let actual := StockIndexedUnifiedPRScaffold.valuePR j c
  chooseZero (sub demand actual) good .zero

def depthTest : PR 3 := .recN (inc .zero) depthTestStep

theorem depthExact (c : Ctx) (a : Fm) (n : Nat) :
    run3 depthTest n (form a) (vec c)=1 ↔
      ∀ j, j<n → (formula a).depth j≤c.getD j 0 := by
  induction n with
  | zero =>
    constructor
    · intro _ j h; omega
    · intro _; rfl
  | succ n ih =>
    change depthTestStep.eval (cons (run3 depthTest n (form a) (vec c))
      (cons n (cons (form a) (cons (vec c) Fin.elim0)))) = 1 ↔ _
    rw [depthTestStep,runChoose,runSub,runTwo,runInc,runInc,
      StockIndexedUnifiedPRScaffold.valueExact _ _ _ c rfl]
    change (if test formPR (form a) (n+1+1) - (c[n]?).getD 0=0
      then run3 depthTest n (form a) (vec c) else 0) = 1 ↔ _
    rw [formFromWord]
    have d : coord (n+1+1) (formula a)=(formula a).depth n := by
      unfold coord
      rw [ite_eq_right (by omega),ite_eq_right (by omega),show n+1+1-2=n by omega]
    rw [d]
    change (if (formula a).depth n-c.getD n 0=0 then run3 depthTest n (form a) (vec c) else 0)=1 ↔ _
    simp only [Nat.sub_eq_zero_iff_le]
    by_cases good : (formula a).depth n ≤ c.getD n 0
    · rw [ite_eq_left good,ih]
      constructor
      · intro h j bound
        by_cases e : j=n
        · subst j; exact good
        · exact h _ (by omega)
      · intro h j bound
        exact h _ (by omega)
    · rw [ite_eq_right good]
      constructor
      · simp
      · intro h
        exact False.elim (good (h n (by omega)))

def wfPR : PR 2 :=
  let a := PR.proj 0
  let c := PR.proj 1
  let n := one lenPR c
  let width := two formPR a (inc .zero)
  let tag := two formPR a .zero
  chooseZero tag .zero
    (chooseZero (sub width n) (three depthTest n a c) .zero)

theorem wfFromWord (c : Ctx) (a : Fm) :
    test wfPR (form a) (vec c)=1 ↔ a.wf c=true := by
  unfold test wfPR
  rw [runChoose,runTwo,runChoose,runSub,runTwo,runOne,runInc,runThree,runOne]
  change (if test formPR (form a) 0=0 then 0 else
    (if test formPR (form a) 1 - Aperture.Code.unary lenPR (vec c)=0 then
      run3 depthTest (Aperture.Code.unary lenPR (vec c)) (form a) (vec c) else 0))=1 ↔ a.wf c=true
  rw [lenExact,formFromWord,formFromWord,finiteExact]
  simp only [Nat.sub_eq_zero_iff_le]
  cases e : (formula a).tagged <;> by_cases h : (formula a).width≤c.length <;> simp [e,h,coord,depthExact]

#print axioms depthExact
#print axioms wfFromWord
end StockIndexedSourcePRWell
