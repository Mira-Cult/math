import OrdinalAnalysisAdaptersGoodsteinMathlib436.ActualGraphFormulas
import ArithmeticCoding.PRCourse

/-! Fixed parameterized arithmetic formula for membership in the
literal finite exponent alphabets, and actual uniform satisfaction
of the ordinary L2 no-descending-graph formula. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open Aperture.Bridge Aperture.Code Aperture.Batch FiniteTrace.PRCourse
open BeeperPA.Ordinal BeeperPA.Ordinal.Coding L2Logic.CodedOmega L2Logic.L2

def maxCode {n : Nat} (a b : PR n) : PR n := ltIf a b b a

theorem maxCodeExact {n : Nat} (a b : PR n) (xs : Fin n→Nat) :
    (maxCode a b).eval xs=max (a.eval xs) (b.eval xs) := by
  unfold maxCode
  rw [runLt]
  by_cases h : a.eval xs < b.eval xs
  · simp [h,max_eq_right (Nat.le_of_lt h)]
  · simp [h,max_eq_left (Nat.le_of_not_gt h)]

def depthStep : PR 2 :=
  chooseZero (.proj 0) .zero (maxCode (inc (prev currentExp)) (prev currentTail))
def depthCode : PR 1 := course depthStep

theorem depthCodeExact (a : RawE0) : unary depthCode (code a)=depth a := by
  induction a with
  | zero =>
    rw [depthCode,code_zero,courseCorrect]
    change test depthStep 0 (Aperture.KB.pack (values depthStep 0))=0
    unfold depthStep test
    rw [runChoose]
    rfl
  | cons e r ihe ihr =>
    let N := encode (code e) (code r)+1
    let tab := Aperture.KB.pack (values depthStep N)
    have ex : test currentExp N tab=code e := by
      simp [N,currentExp,expCode,test,runOne,runFirst,runPred,PR.eval,cons,decoded]
    have ta : test currentTail N tab=code r := by
      simp [N,currentTail,tailCode,test,runOne,runSecond,runPred,PR.eval,cons,decoded]
    have he : test currentExp N tab<N := by
      rw [ex]
      have := pair_le_left (code e) (code r)
      dsimp [N]
      omega
    have hr : test currentTail N tab<N := by
      rw [ta]
      have := pair_le_right (code e) (code r)
      dsimp [N]
      omega
    rw [code_cons]
    change unary depthCode N = max (depth e+1) (depth r)
    dsimp only [depthCode]
    rw [courseCorrect]
    change depthStep.eval (cons N (cons tab Fin.elim0))=_
    rw [depthStep,runChoose]
    have nz : N≠0 := by dsimp [N]; omega
    change (if N=0 then 0 else _) = _
    rw [ite_eq_right nz,maxCodeExact,runInc]
    change max (test (prev currentExp) N tab+1) (test (prev currentTail) N tab)=_
    rw [prevCorrect depthStep currentExp N he,prevCorrect depthStep currentTail N hr,ex,ta]
    exact congrArg₂ max (congrArg (fun x=>x+1) ihe) ihr

def domainCode : PR 2 :=
  chooseZero (one validCode (.proj 1)) .zero
    (ltIf (.proj 0) (one depthCode (.proj 1)) .zero (constant 1))

theorem domainCodeExact (j u : Nat) : test domainCode j u=1 ↔ domain j u := by
  unfold domainCode test
  rw [runChoose,runOne,runLt,runOne,runConstant]
  change (if unary validCode u=0 then 0 else if j<unary depthCode u then 0 else 1)=1 ↔ _
  have dep : unary depthCode u=depth (read u) := by rw [←code_read u,depthCodeExact,read_code]
  rw [dep,numeric_valid]
  unfold domain Alphabet
  cases (read u).isCNF <;> simp [not_lt]

/-- Fixed ordinary arithmetic formulas for the two literal alphabet
predicates, chosen before any roster or satisfaction real. -/
theorem alphabetFormulas :
    ∃ D C : PALogic.Spec.PA.Form,
      (∀ env, D.holds env ↔ domain (env 4) (env 1)) ∧
      (∀ env, C.holds env ↔ rawR (env 2) (env 1)) := by
  obtain ⟨D,hD⟩ := PALogic.PRRepresentation.allPR domainCode
    (v2 (PALogic.Spec.PA.Term.var 4) (.var 1)) (.num 1)
  obtain ⟨C,hC⟩ := PALogic.PRRepresentation.allPR rawLess
    (v2 (PALogic.Spec.PA.Term.var 2) (.var 1)) (.num 1)
  refine ⟨D,C,fun env=>?_ ,fun env=>?_⟩
  · rw [hD,PALogic.PATrace.eval_num]
    change test domainCode (env 4) (env 1)=1 ↔ _
    exact domainCodeExact _ _
  · rw [hC,PALogic.PATrace.eval_num]
    change test rawLess (env 2) (env 1)=1 ↔ _
    rw [←code_read (env 2),←code_read (env 1),rawLess_exact]
    simp [rawR,read_code]

theorem closedUniformWOSatisfaction :
    ∃ D C : Form, IsArith D ∧ IsArith C ∧
      ∀ R S : Real, Compositional R S → Comprehension S R →
        ∀ j, Sat S [(4,j)] [] (wellOrderFormula D C) := by
  obtain ⟨D,C,hD,hC⟩ := alphabetFormulas
  refine ⟨ofPA D,ofPA C,Arithmetic.ofPA_arith D,Arithmetic.ofPA_arith C,fun R S h c=>?_⟩
  apply uniformCodedTowerFormula h c (actualGraphFormulas R)
  · intro j I i u
    rw [pa_absolute,hD]
    rfl
  · intro j I i u v
    rw [pa_absolute,hC]
    rfl

theorem closedUniformModelWOSatisfaction :
    ∃ D C : Form, IsArith D ∧ IsArith C ∧
      ∀ R S : Real, Compositional R S → ModelArithmeticComprehension S →
        ∀ j, Sat S [(4,j)] [] (wellOrderFormula D C) := by
  obtain ⟨D,C,hD,hC,h⟩ := closedUniformWOSatisfaction
  exact ⟨D,C,hD,hC,fun R S hs hc=>h R S hs ((modelComprehension_iff hs).mp hc)⟩

#print axioms closedUniformModelWOSatisfaction
#print axioms depthCodeExact
#print axioms domainCodeExact
#print axioms closedUniformWOSatisfaction
end OrdinalProperties.Goodstein.Coded
