import PALogic.NumericCheck.PASyntaxPR
import ArithmeticCoding.ParametricCourse

/-! Actual free-variable and substitution-safety decision programs for
canonical PALogic syntax bodies. The shared numeric course is bounded by
the existing Cantor code of the formula or term. -/
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.NumericSyntax
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB

private def orPR {k : Nat} (a b : PR k) := chooseZero a b (constant 1)
private def andPR {k : Nat} (a b : PR k) := chooseZero a .zero b
private def negPR {k : Nat} (a : PR k) := chooseZero a (constant 1) .zero
private def bit (p : Prop) [Decidable p] := if p then 1 else 0
private theorem orBit (p q : Prop) [Decidable p] [Decidable q] :
    (if bit p=0 then bit q else 1)=bit (p∨q) := by unfold bit;split <;> split <;> simp_all
private theorem andBit (p q : Prop) [Decidable p] [Decidable q] :
    (if bit p=0 then 0 else bit q)=bit (p∧q) := by unfold bit;split <;> split <;> simp_all
private theorem negBit (p : Prop) [Decidable p] :
    (if bit p=0 then 1 else 0)=bit (¬ p) := by unfold bit;split <;> simp_all
private theorem parentStrict (k x : Nat) (h : 0<k) : x < pair k x :=
  Nat.lt_of_le_of_lt (show x≤encode 0 x from encode_leRight 0 x) (encode_lt_left h (Nat.le_refl x))
private theorem prior (s : PR 3) (a n i : Nat) (h : i<n) :
    ((unpack (pack (paramTable s a n)))[n-1-i]?).getD 0 = test (paramCoursePR s) i a := by
  rw [unpack_pack,paramPrevious _ _ _ _ h]; rfl

def varStep : PR 3 :=
  let x := PR.proj (0:Fin 3)
  let i := PR.proj (1:Fin 3)
  let v := PR.proj (2:Fin 3)
  let k := one first i
  let a := one second i
  let c := lookupPrev v i a
  let l := lookupPrev v i (one first a)
  let r := lookupPrev v i (one second a)
  chooseZero k (eqIf x a (constant 1) .zero)
    (eqIf k (constant 2) c
      (eqIf k (constant 3) (orPR l r)
        (eqIf k (constant 4) (orPR l r) .zero)))

def varPR : PR 2 := paramCoursePR varStep

private theorem varStepExact (x i s : Nat) : step3 varStep x i s =
    let k := (decode i).1
    let a := (decode i).2
    let v j := ((unpack s)[i-1-j]?).getD 0
    if k=0 then bit (x=a) else if k=2 then v a
    else if k=3 ∨ k=4 then (if v (decode a).1=0 then v (decode a).2 else 1) else 0 := by
  unfold step3 varStep orPR bit
  simp only [runChoose,runEq,runConstant,runOne,runFirst,runSecond,lookupPrevExact]
  change (if (decode i).1=0 then _ else if (decode i).1=2 then _ else if (decode i).1=3 then _ else if (decode i).1=4 then _ else 0) = _
  by_cases h₃ : (decode i).1=3 <;> by_cases h₄ : (decode i).1=4 <;> simp [h₃,h₄] <;> rfl

theorem varExact (t : Term) (x : Nat) : test varPR (termCode t) x=bit (x∈t.vars) := by
  induction t with
  | var i => rw [varPR,paramCoursePR_exact,varStepExact,termCode,decoded];simp [bit,Term.vars]
  | zero => rw [varPR,paramCoursePR_exact,varStepExact,termCode,decoded];rfl
  | succ t ih =>
    rw [varPR,paramCoursePR_exact,varStepExact,termCode,decoded]
    change ((unpack (pack (paramTable varStep x (pair 2 (termCode t)))))[pair 2 (termCode t)-1-termCode t]?).getD 0 = _
    rw [prior _ _ _ _ (parentStrict 2 _ (by decide))]
    exact ih
  | add t u ih jh =>
    rw [varPR,paramCoursePR_exact,varStepExact,termCode,decoded]
    simp only [Nat.reduceEqDiff,↓reduceIte,true_or,decoded]
    rw [prior _ _ _ _ (Nat.lt_of_le_of_lt (encode_leLeft ..) (parentStrict _ _ (by decide))),
      prior _ _ _ _ (Nat.lt_of_le_of_lt (encode_leRight ..) (parentStrict _ _ (by decide)))]
    rw [varPR] at ih jh
    rw [ih,jh,orBit];simp [Term.vars,bit]
  | mul t u ih jh =>
    rw [varPR,paramCoursePR_exact,varStepExact,termCode,decoded]
    simp only [Nat.reduceEqDiff,↓reduceIte,or_true,decoded]
    rw [prior _ _ _ _ (Nat.lt_of_le_of_lt (encode_leLeft ..) (parentStrict _ _ (by decide))),
      prior _ _ _ _ (Nat.lt_of_le_of_lt (encode_leRight ..) (parentStrict _ _ (by decide)))]
    rw [varPR] at ih jh
    rw [ih,jh,orBit];simp [Term.vars,bit]

def freeStep : PR 3 :=
  let x := PR.proj (0:Fin 3)
  let i := PR.proj (1:Fin 3)
  let v := PR.proj (2:Fin 3)
  let k := one first i
  let a := one second i
  let l := one first a
  let r := one second a
  let atoms := orPR (two varPR l x) (two varPR r x)
  chooseZero k atoms
    (eqIf k (constant 1) atoms
      (eqIf k (constant 3) (orPR (lookupPrev v i l) (lookupPrev v i r))
        (eqIf k (constant 4) (lookupPrev v i a)
          (eqIf k (constant 5) (eqIf x l .zero (lookupPrev v i r)) .zero))))

def freePR : PR 2 := paramCoursePR freeStep

private theorem freeStepExact (x i s : Nat) : step3 freeStep x i s =
    let k := (decode i).1
    let a := (decode i).2
    let l := (decode a).1
    let r := (decode a).2
    let v j := ((unpack s)[i-1-j]?).getD 0
    if k=0 ∨ k=1 then (if test varPR l x=0 then test varPR r x else 1)
    else if k=3 then (if v l=0 then v r else 1) else if k=4 then v a
    else if k=5 then (if x=l then 0 else v r) else 0 := by
  unfold step3 freeStep orPR
  simp only [runChoose,runEq,runConstant,runOne,runFirst,runSecond,runTwo,lookupPrevExact]
  change (if (decode i).1=0 then _ else if (decode i).1=1 then _ else if (decode i).1=3 then _ else if (decode i).1=4 then _ else if (decode i).1=5 then _ else 0) = _
  by_cases h₀ : (decode i).1=0 <;> by_cases h₁ : (decode i).1=1 <;> simp [h₀,h₁] <;> rfl

theorem freeExact (p : Form) (x : Nat) : test freePR (formCode p) x=bit (x∈p.freeVars) := by
  induction p with
  | eq t u =>
    rw [freePR,paramCoursePR_exact,freeStepExact,formCode,decoded]
    simp only [Nat.reduceEqDiff,↓reduceIte,true_or,decoded]
    rw [varExact,varExact,orBit];simp [Form.freeVars,bit]
  | lt t u =>
    rw [freePR,paramCoursePR_exact,freeStepExact,formCode,decoded]
    simp only [Nat.reduceEqDiff,↓reduceIte,or_true,decoded]
    rw [varExact,varExact,orBit];simp [Form.freeVars,bit]
  | imp p q ih jh =>
    rw [freePR,paramCoursePR_exact,freeStepExact,formCode,decoded]
    simp only [Nat.reduceEqDiff,↓reduceIte,or_false,decoded]
    rw [prior _ _ _ _ (Nat.lt_of_le_of_lt (encode_leLeft ..) (parentStrict _ _ (by decide))),
      prior _ _ _ _ (Nat.lt_of_le_of_lt (encode_leRight ..) (parentStrict _ _ (by decide)))]
    rw [freePR] at ih jh
    rw [ih,jh,orBit];simp [Form.freeVars,bit]
  | neg p ih =>
    rw [freePR,paramCoursePR_exact,freeStepExact,formCode,decoded]
    change ((unpack (pack (paramTable freeStep x (pair 4 (formCode p)))))[pair 4 (formCode p)-1-formCode p]?).getD 0 = _
    rw [prior _ _ _ _ (parentStrict 4 _ (by decide))]
    exact ih
  | all y p ih =>
    rw [freePR,paramCoursePR_exact,freeStepExact,formCode,decoded]
    simp only [Nat.reduceEqDiff,↓reduceIte,or_false,decoded]
    rw [prior _ _ _ _ (Nat.lt_of_le_of_lt (encode_leRight ..) (parentStrict _ _ (by decide)))]
    rw [freePR] at ih
    rw [ih]
    by_cases h : x=y <;> simp [Form.freeVars,bit,h]

def safeStep : PR 3 :=
  let param := PR.proj (0:Fin 3)
  let x := one first param
  let t := one second param
  let i := PR.proj (1:Fin 3)
  let v := PR.proj (2:Fin 3)
  let k := one first i
  let a := one second i
  let l := one first a
  let r := one second a
  chooseZero k (constant 1)
    (eqIf k (constant 1) (constant 1)
      (eqIf k (constant 3) (andPR (lookupPrev v i l) (lookupPrev v i r))
        (eqIf k (constant 4) (lookupPrev v i a)
          (eqIf k (constant 5) (eqIf x l (constant 1)
            (andPR (negPR (two varPR t l)) (lookupPrev v i r))) .zero))))

def safePR : PR 2 := paramCoursePR safeStep

private theorem safeStepExact (param i s : Nat) : step3 safeStep param i s =
    let k := (decode i).1
    let a := (decode i).2
    let l := (decode a).1
    let r := (decode a).2
    let v j := ((unpack s)[i-1-j]?).getD 0
    if k=0 ∨ k=1 then 1
    else if k=3 then (if v l=0 then 0 else v r) else if k=4 then v a
    else if k=5 then (if (decode param).1=l then 1 else
      if (if test varPR (decode param).2 l=0 then 1 else 0)=0 then 0 else v r) else 0 := by
  unfold step3 safeStep andPR negPR
  simp only [runChoose,runEq,runConstant,runOne,runFirst,runSecond,runTwo,lookupPrevExact]
  change (if (decode i).1=0 then 1 else if (decode i).1=1 then 1 else if (decode i).1=3 then _ else if (decode i).1=4 then _ else if (decode i).1=5 then _ else 0) = _
  by_cases h₀ : (decode i).1=0 <;> by_cases h₁ : (decode i).1=1 <;>
    simp only [h₀,h₁,false_or,true_or,or_true,↓reduceIte] <;> rfl


/-- Decidable capture-safety predicate by recursion on the actual formula. -/
def safeBool (x : Nat) (t : Term) : Form → Bool
  | .eq _ _ | .lt _ _ => true
  | .imp p q => safeBool x t p && safeBool x t q
  | .neg p => safeBool x t p
  | .all y p => decide (x=y) || (decide (y∉t.vars) && safeBool x t p)

theorem safeBoolExact (x : Nat) (t : Term) (p : Form) : safeBool x t p=true ↔ SafeSubst x t p := by
  induction p with
  | eq | lt => simp [safeBool,SafeSubst]
  | imp p q ih jh => simp only [safeBool,Bool.and_eq_true,SafeSubst,ih,jh]
  | neg p ih => exact ih
  | all y p ih =>
    simp only [safeBool,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,SafeSubst,ih]
    exact ⟨fun h => h.imp Eq.symm id,fun h => h.imp Eq.symm id⟩

private theorem safeBit (x : Nat) (t : Term) (p : Form) :
    test safePR (formCode p) (encode x (termCode t))=bit (safeBool x t p=true) := by
  induction p with
  | eq a b => rw [safePR,paramCoursePR_exact,safeStepExact,formCode,decoded];rfl
  | lt a b => rw [safePR,paramCoursePR_exact,safeStepExact,formCode,decoded];rfl
  | imp p q ih jh =>
    rw [safePR,paramCoursePR_exact,safeStepExact,formCode,decoded]
    simp only [Nat.reduceEqDiff,↓reduceIte,or_false,decoded]
    rw [prior _ _ _ _ (Nat.lt_of_le_of_lt (encode_leLeft ..) (parentStrict _ _ (by decide))),
      prior _ _ _ _ (Nat.lt_of_le_of_lt (encode_leRight ..) (parentStrict _ _ (by decide)))]
    rw [safePR] at ih jh
    rw [ih,jh,andBit];simp [safeBool,bit]
  | neg p ih =>
    rw [safePR,paramCoursePR_exact,safeStepExact,formCode,decoded]
    change ((unpack (pack (paramTable safeStep (encode x (termCode t)) (pair 4 (formCode p)))))[pair 4 (formCode p)-1-formCode p]?).getD 0 = _
    rw [prior _ _ _ _ (parentStrict 4 _ (by decide))]
    exact ih
  | all y p ih =>
    rw [safePR,paramCoursePR_exact,safeStepExact,formCode,decoded]
    simp only [Nat.reduceEqDiff,↓reduceIte,or_false,decoded]
    rw [prior _ _ _ _ (Nat.lt_of_le_of_lt (encode_leRight ..) (parentStrict _ _ (by decide))),varExact,negBit]
    rw [safePR] at ih
    rw [ih,andBit]
    by_cases h : x=y <;> simp [safeBool,bit,h]

theorem safeExact (x : Nat) (t : Term) (p : Form) :
    test safePR (formCode p) (encode x (termCode t))=1 ↔ SafeSubst x t p := by
  rw [safeBit,←safeBoolExact]
  unfold bit
  split <;> simp_all

theorem safeNonzero (x : Nat) (t : Term) (p : Form) :
    test safePR (formCode p) (encode x (termCode t))≠0 ↔ SafeSubst x t p := by
  rw [safeBit,←safeBoolExact]
  unfold bit
  split <;> simp_all

theorem freeNonzero (p : Form) (x : Nat) : test freePR (formCode p) x≠0 ↔ x∈p.freeVars := by
  rw [freeExact]
  unfold bit
  split <;> simp_all

#print axioms safeExact
#print axioms varExact
#print axioms freeExact
end PALogic.Spec.PA.NumericSyntax
