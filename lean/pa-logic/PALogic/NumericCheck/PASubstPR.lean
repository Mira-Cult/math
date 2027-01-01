import PALogic.NumericCheck.PASyntaxPR
import ArithmeticCoding.ParametricCourse

/-! Exact capture-agnostic syntax substitution of the original PALogic
operations. Capture safety is separately tested by PAVarsPR.safePR. -/
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.NumericSyntax
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB

private theorem parentStrict (k x : Nat) (h : 0<k) : x < pair k x :=
  Nat.lt_of_le_of_lt (show x≤encode 0 x from encode_leRight 0 x) (encode_lt_left h (Nat.le_refl x))
private theorem prior (s : PR 3) (a n i : Nat) (h : i<n) :
    ((unpack (pack (paramTable s a n)))[n-1-i]?).getD 0 = test (paramCoursePR s) i a := by
  rw [unpack_pack,paramPrevious _ _ _ _ h]; rfl

def termSubStep : PR 3 :=
  let param := PR.proj (0:Fin 3)
  let x := one first param
  let t := one second param
  let i := PR.proj (1:Fin 3)
  let v := PR.proj (2:Fin 3)
  let k := one first i
  let a := one second i
  let c := lookupPrev v i a
  let l := lookupPrev v i (one first a)
  let r := lookupPrev v i (one second a)
  chooseZero k (eqIf x a t i)
    (eqIf k (constant 2) (Aperture.Code.pair k c)
      (eqIf k (constant 3) (Aperture.Code.pair k (Aperture.Code.pair l r))
        (eqIf k (constant 4) (Aperture.Code.pair k (Aperture.Code.pair l r)) i)))

def termSubPR : PR 2 := paramCoursePR termSubStep

private theorem termSubStepExact (param i s : Nat) : step3 termSubStep param i s =
    let k := (decode i).1
    let a := (decode i).2
    let v j := ((unpack s)[i-1-j]?).getD 0
    if k=0 then (if (decode param).1=a then (decode param).2 else i) else if k=2 then encode k (v a)
    else if k=3 ∨ k=4 then encode k (encode (v (decode a).1) (v (decode a).2)) else i := by
  unfold step3 termSubStep
  simp only [runChoose,runEq,runConstant,runOne,runFirst,runSecond,runPair,lookupPrevExact]
  change (if (decode i).1=0 then (if (decode param).1=(decode i).2 then (decode param).2 else i) else if (decode i).1=2 then encode (decode i).1 _ else if (decode i).1=3 then encode (decode i).1 _ else if (decode i).1=4 then encode (decode i).1 _ else i) = _
  by_cases h₃ : (decode i).1=3 <;> by_cases h₄ : (decode i).1=4 <;> simp [h₃,h₄] <;> rfl

theorem termSubExact (p : Term) (x : Nat) (t : Term) :
    test termSubPR (termCode p) (encode x (termCode t))=termCode (p.subst x t) := by
  induction p with
  | var i => rw [termSubPR,paramCoursePR_exact,termSubStepExact,termCode,decoded,Term.subst];simp only [↓reduceIte,decoded];by_cases h : x=i <;> simp [h,eq_comm,termCode]
  | zero => rw [termSubPR,paramCoursePR_exact,termSubStepExact,termCode,decoded];rfl
  | succ p ih =>
    rw [termSubPR,paramCoursePR_exact,termSubStepExact,termCode,decoded]
    change encode 2 (((unpack (pack (paramTable termSubStep (encode x (termCode t)) (pair 2 (termCode p)))))[pair 2 (termCode p)-1-termCode p]?).getD 0) = _
    rw [prior _ _ _ _ (parentStrict 2 _ (by decide))]
    rw [termSubPR] at ih
    rw [ih];rfl
  | add p q ih jh =>
    rw [termSubPR,paramCoursePR_exact,termSubStepExact,termCode,decoded]
    simp only [Nat.reduceEqDiff,↓reduceIte,true_or,decoded]
    rw [prior _ _ _ _ (Nat.lt_of_le_of_lt (encode_leLeft ..) (parentStrict _ _ (by decide))),
      prior _ _ _ _ (Nat.lt_of_le_of_lt (encode_leRight ..) (parentStrict _ _ (by decide)))]
    rw [termSubPR] at ih jh;rw [ih,jh];rfl
  | mul p q ih jh =>
    rw [termSubPR,paramCoursePR_exact,termSubStepExact,termCode,decoded]
    simp only [Nat.reduceEqDiff,↓reduceIte,or_true,decoded]
    rw [prior _ _ _ _ (Nat.lt_of_le_of_lt (encode_leLeft ..) (parentStrict _ _ (by decide))),
      prior _ _ _ _ (Nat.lt_of_le_of_lt (encode_leRight ..) (parentStrict _ _ (by decide)))]
    rw [termSubPR] at ih jh;rw [ih,jh];rfl

def formSubStep : PR 3 :=
  let param := PR.proj (0:Fin 3)
  let x := one first param
  let i := PR.proj (1:Fin 3)
  let v := PR.proj (2:Fin 3)
  let k := one first i
  let a := one second i
  let l := one first a
  let r := one second a
  let atom := Aperture.Code.pair k (Aperture.Code.pair (two termSubPR l param) (two termSubPR r param))
  chooseZero k atom
    (eqIf k (constant 1) atom
      (eqIf k (constant 3) (Aperture.Code.pair k (Aperture.Code.pair (lookupPrev v i l) (lookupPrev v i r)))
        (eqIf k (constant 4) (Aperture.Code.pair k (lookupPrev v i a))
          (eqIf k (constant 5) (eqIf x l i (Aperture.Code.pair k (Aperture.Code.pair l (lookupPrev v i r)))) i))))

def formSubPR : PR 2 := paramCoursePR formSubStep

private theorem formSubStepExact (param i s : Nat) : step3 formSubStep param i s =
    let k := (decode i).1
    let a := (decode i).2
    let l := (decode a).1
    let r := (decode a).2
    let v j := ((unpack s)[i-1-j]?).getD 0
    if k=0 ∨ k=1 then encode k (encode (test termSubPR l param) (test termSubPR r param))
    else if k=3 then encode k (encode (v l) (v r)) else if k=4 then encode k (v a)
    else if k=5 then (if (decode param).1=l then i else encode k (encode l (v r))) else i := by
  unfold step3 formSubStep
  simp only [runChoose,runEq,runConstant,runOne,runFirst,runSecond,runPair,runTwo,lookupPrevExact]
  change (if (decode i).1=0 then encode (decode i).1 _ else if (decode i).1=1 then encode (decode i).1 _ else if (decode i).1=3 then encode (decode i).1 _ else if (decode i).1=4 then encode (decode i).1 _ else if (decode i).1=5 then (if (decode param).1=(decode (decode i).2).1 then i else encode (decode i).1 _) else i) = _
  by_cases h₀ : (decode i).1=0 <;> by_cases h₁ : (decode i).1=1 <;> simp [h₀,h₁] <;> rfl

theorem formSubExact (p : Form) (x : Nat) (t : Term) :
    test formSubPR (formCode p) (encode x (termCode t))=formCode (p.subst x t) := by
  induction p with
  | eq a b =>
    rw [formSubPR,paramCoursePR_exact,formSubStepExact,formCode,decoded]
    simp only [Nat.reduceEqDiff,↓reduceIte,true_or,decoded,termSubExact];rfl
  | lt a b =>
    rw [formSubPR,paramCoursePR_exact,formSubStepExact,formCode,decoded]
    simp only [Nat.reduceEqDiff,↓reduceIte,or_true,decoded,termSubExact];rfl
  | imp p q ih jh =>
    rw [formSubPR,paramCoursePR_exact,formSubStepExact,formCode,decoded]
    simp only [Nat.reduceEqDiff,↓reduceIte,or_false,decoded]
    rw [prior _ _ _ _ (Nat.lt_of_le_of_lt (encode_leLeft ..) (parentStrict _ _ (by decide))),
      prior _ _ _ _ (Nat.lt_of_le_of_lt (encode_leRight ..) (parentStrict _ _ (by decide)))]
    rw [formSubPR] at ih jh;rw [ih,jh];rfl
  | neg p ih =>
    rw [formSubPR,paramCoursePR_exact,formSubStepExact,formCode,decoded]
    change encode 4 (((unpack (pack (paramTable formSubStep (encode x (termCode t)) (pair 4 (formCode p)))))[pair 4 (formCode p)-1-formCode p]?).getD 0) = _
    rw [prior _ _ _ _ (parentStrict 4 _ (by decide))]
    rw [formSubPR] at ih;rw [ih];rfl
  | all y p ih =>
    rw [formSubPR,paramCoursePR_exact,formSubStepExact,formCode,decoded]
    simp only [Nat.reduceEqDiff,↓reduceIte,or_false,decoded]
    rw [prior _ _ _ _ (Nat.lt_of_le_of_lt (encode_leRight ..) (parentStrict _ _ (by decide)))]
    rw [formSubPR] at ih;rw [ih]
    by_cases h : x=y <;> simp [Form.subst,formCode,h,eq_comm]

#print axioms termSubExact
#print axioms formSubExact
end PALogic.Spec.PA.NumericSyntax
