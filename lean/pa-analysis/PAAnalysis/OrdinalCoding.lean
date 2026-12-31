import PAAnalysis.Ordinal
import ArithmeticCoding.PRCourse
import ArithmeticCoding.Numeric
import ArithmeticCoding.FastPairing

/-! The classical CNF syntax used by the PA cut-elimination library,
with its actual natural encoding and PR decision programs.
No operational clock or BH notation is imported. -/
namespace BeeperPA.Ordinal.Coding
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
open FiniteTrace.PRCourse

def code : RawE0 → Nat
  | .zero => 0
  | .cons e r => encodeFast (code e) (code r)+1

@[simp] theorem code_zero : code .zero=0 := rfl
theorem code_cons (e r : RawE0) : code (.cons e r)=encode (code e) (code r)+1 := by
  rw [code,encodeFast_eq]

theorem pair_le_left (a b : Nat) : a≤encode a b := by
  unfold encode
  have h := tri_lower (a+b)
  omega

theorem pair_le_right (a b : Nat) : b≤encode a b := by
  unfold encode
  omega

theorem decode_left_small (n : Nat) : (decodeFast n).1<n+1 := by
  have h := decodeFast_inverse n
  have e := pair_le_left (decodeFast n).1 (decodeFast n).2
  omega

theorem decode_right_small (n : Nat) : (decodeFast n).2<n+1 := by
  have h := decodeFast_inverse n
  have e := pair_le_right (decodeFast n).1 (decodeFast n).2
  omega

def read : Nat → RawE0
  | 0 => .zero
  | n+1 => .cons (read (decodeFast n).1) (read (decodeFast n).2)
termination_by n => n
decreasing_by all_goals first | exact decode_left_small _ | exact decode_right_small _

theorem read_code (a : RawE0) : read (code a)=a := by
  induction a with
  | zero => rw [code_zero,read]
  | cons e r ih₁ ih₂ =>
    rw [code_cons,read,decodeFast_eq,decoded,ih₁,ih₂]

theorem code_read (n : Nat) : code (read n)=n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [read,code_zero]
    | succ n => rw [read,code_cons,ih _ (decode_left_small _),ih _ (decode_right_small _),decodeFast_inverse]

theorem code_inj {a b : RawE0} (h : code a=code b) : a=b := by
  have e := congrArg read h
  simpa only [read_code] using e

theorem pair_smaller (a b x y : Nat) (ha : a<x) (hb : b<y) : encode a b<encode x y := by
  have hs : tri (a+b+1)≤tri (x+y) := by
    have mono : ∀ u v, u≤v → tri u≤tri v := by
      intro u v
      induction v with
      | zero =>
        intro he
        have e : u=0 := by omega
        rw [e]
        exact Nat.le_refl _
      | succ v ih =>
        intro he
        by_cases e : u=v+1
        · rw [e]
          exact Nat.le_refl _
        · have hh := ih (by omega)
          simp only [tri]
          omega
    exact mono _ _ (by omega)
  unfold encode
  rw [tri] at hs
  omega

def leftArg : PR 2 := one first (.proj 0)
def rightArg : PR 2 := one second (.proj 0)
def expCode {k : Nat} (z : PR k) : PR k := one first (one pred z)
def tailCode {k : Nat} (z : PR k) : PR k := one second (one pred z)
def expPair : PR 2 := pair (expCode leftArg) (expCode rightArg)
def tailPair : PR 2 := pair (tailCode leftArg) (tailCode rightArg)

/-- Lexicographic comparison of raw CNF trees. Every recursive table
request is at a strictly smaller Cantor pair. -/
def compareStep : PR 2 :=
  chooseZero rightArg .zero
    (chooseZero leftArg (constant 1)
      (eqIf (expCode leftArg) (expCode rightArg) (prev tailPair) (prev expPair)))

def rawLess : PR 2 := one (course compareStep) (pair (.proj 0) (.proj 1))

theorem rawLess_at (a b : Nat) :
    test rawLess a b = unary (course compareStep) (encode a b) := by
  unfold rawLess test
  rw [runOne,runPair]
  rfl

theorem expPair_at (e r f s tab : Nat) :
    test expPair (encode (encode e r+1) (encode f s+1)) tab = encode e f := by
  unfold test expPair expCode leftArg rightArg
  simp only [runPair,runOne,runFirst,runSecond,runPred,PR.eval,cons,Fin.cases_zero,decoded,Nat.add_sub_cancel]

theorem tailPair_at (e r f s tab : Nat) :
    test tailPair (encode (encode e r+1) (encode f s+1)) tab = encode r s := by
  unfold test tailPair tailCode leftArg rightArg
  simp only [runPair,runOne,runFirst,runSecond,runPred,PR.eval,cons,Fin.cases_zero,decoded,Nat.add_sub_cancel]

theorem rawLess_zero_right (x : Nat) : test rawLess x 0=0 := by
  rw [rawLess_at,courseCorrect]
  unfold test compareStep rightArg
  simp only [runChoose,runOne,runSecond,PR.eval,cons,Fin.cases_zero,decoded]
  rfl

theorem rawLess_zero_left (y : Nat) (hy : y≠0) : test rawLess 0 y=1 := by
  rw [rawLess_at,courseCorrect]
  unfold test compareStep leftArg rightArg
  simp only [runChoose,runOne,runFirst,runSecond,runConstant,PR.eval,cons,Fin.cases_zero,decoded,ite_eq_right hy]
  rfl

theorem rawLess_cons (e r f s : Nat) :
    test rawLess (encode e r+1) (encode f s+1) =
      if e=f then test rawLess r s else test rawLess e f := by
  rw [rawLess_at,courseCorrect]
  unfold test compareStep
  simp only [runChoose,runEq,runConstant,leftArg,rightArg,expCode,runOne,runFirst,runSecond,runPred,
    PR.eval,cons,Fin.cases_zero,decoded,Nat.add_sub_cancel,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false]
  let q := encode (encode e r+1) (encode f s+1)
  let tab := pack (values compareStep q)
  change (if e=f then test (prev tailPair) q tab else test (prev expPair) q tab)=_
  have htail : test tailPair q tab<q := by
    rw [tailPair_at]
    exact pair_smaller _ _ _ _ (by have h := pair_le_right e r; omega) (by have h := pair_le_right f s; omega)
  have hexp : test expPair q tab<q := by
    rw [expPair_at]
    exact pair_smaller _ _ _ _ (by have h := pair_le_left e r; omega) (by have h := pair_le_left f s; omega)
  rw [prevCorrect _ _ _ htail,prevCorrect _ _ _ hexp,tailPair_at,expPair_at,←rawLess_at,←rawLess_at]
  rfl

theorem rawLess_exact (a b : RawE0) :
    test rawLess (code a) (code b)=if RawE0.ltb a b then 1 else 0 := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact rawLess_zero_right 0
    | cons f s => rw [code_zero,rawLess_zero_left _ (by rw [code_cons]; omega)]; rfl
  | cons e r ihe ihr =>
    cases b with
    | zero => exact rawLess_zero_right _
    | cons f s =>
      rw [code_cons,code_cons,rawLess_cons,ihe,ihr]
      by_cases he : e=f
      · subst f
        simp [RawE0.ltb]
      · have hcode : code e≠code f := fun h => he (code_inj h)
        simp [RawE0.ltb,beq_false_of_ne he,hcode]


def currentExp : PR 2 := expCode (.proj 0)
def currentTail : PR 2 := tailCode (.proj 0)

def validStep : PR 2 :=
  chooseZero (.proj 0) (constant 1)
    (chooseZero (prev currentExp) .zero
      (chooseZero (prev currentTail) .zero
        (chooseZero currentTail (constant 1)
          (chooseZero (two rawLess currentExp (expCode currentTail)) (constant 1) .zero))))

def validCode : PR 1 := course validStep

theorem currentExp_at (e r tab : Nat) :
    test currentExp (encode e r+1) tab=e := by
  unfold test currentExp expCode
  simp only [runOne,runFirst,runPred,PR.eval,cons,Fin.cases_zero,decoded,Nat.add_sub_cancel]

theorem currentTail_at (e r tab : Nat) :
    test currentTail (encode e r+1) tab=r := by
  unfold test currentTail tailCode
  simp only [runOne,runSecond,runPred,PR.eval,cons,Fin.cases_zero,decoded,Nat.add_sub_cancel]

theorem valid_zero : unary validCode 0=1 := by
  rw [validCode,courseCorrect]
  unfold test validStep
  simp only [runChoose,runConstant,PR.eval,cons,Fin.cases_zero]
  rfl

theorem valid_cons (e r : Nat) :
    unary validCode (encode e r+1) =
      if unary validCode e=0 then 0
      else if unary validCode r=0 then 0
      else if r=0 then 1
      else if test rawLess e (decode (r-1)).1=0 then 1 else 0 := by
  rw [validCode,courseCorrect]
  unfold test validStep
  simp only [runChoose,runConstant,runTwo,currentExp,currentTail,expCode,tailCode,runOne,runFirst,runSecond,
    runPred,PR.eval,cons,Fin.cases_zero,decoded,Nat.add_sub_cancel,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false]
  let q := encode e r+1
  let tab := pack (values validStep q)
  change (if test (prev currentExp) q tab=0 then 0
    else if test (prev currentTail) q tab=0 then 0
    else if r=0 then 1
    else if test rawLess e (decode (r-1)).1=0 then 1 else 0) = _
  have he : test currentExp q tab<q := by rw [currentExp_at]; have h := pair_le_left e r; omega
  have hr : test currentTail q tab<q := by rw [currentTail_at]; have h := pair_le_right e r; omega
  rw [prevCorrect _ _ _ he,prevCorrect _ _ _ hr,currentExp_at,currentTail_at]
  rfl

theorem valid_exact (a : RawE0) :
    unary validCode (code a)=if RawE0.isCNF a then 1 else 0 := by
  induction a with
  | zero => exact valid_zero
  | cons e r ihe ihr =>
    rw [code_cons,valid_cons,ihe,ihr]
    cases r with
    | zero =>
      cases h : RawE0.isCNF e <;> simp [RawE0.isCNF,h,code_zero]
    | cons f s =>
      rw [code_cons, Nat.add_sub_cancel,decoded,rawLess_exact]
      cases he : RawE0.isCNF e <;> cases hr : RawE0.isCNF (.cons f s) <;>
        cases hf : RawE0.ltb e f <;> simp [RawE0.isCNF,he,hr,hf]

/-- The total strict decision checks both actual CNF names. -/
def strictCode : PR 2 :=
  chooseZero (one validCode (.proj 0)) .zero
    (chooseZero (one validCode (.proj 1)) .zero (two rawLess (.proj 0) (.proj 1)))

theorem strict_exact (a b : RawE0) :
    test strictCode (code a) (code b) =
      if RawE0.isCNF a && RawE0.isCNF b && RawE0.ltb a b then 1 else 0 := by
  unfold test strictCode
  simp only [runChoose,runTwo,runOne,PR.eval,cons,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 from rfl,Fin.cases_succ,valid_exact,rawLess_exact]
  cases ha : RawE0.isCNF a <;> cases hb : RawE0.isCNF b <;>
    cases hl : RawE0.ltb a b <;> simp_all

theorem numeric_valid (n : Nat) :
    unary validCode n=if RawE0.isCNF (read n) then 1 else 0 := by
  rw [←code_read n,valid_exact,read_code]

theorem numeric_strict (a b : Nat) :
    test strictCode a b =
      if RawE0.isCNF (read a) && RawE0.isCNF (read b) && RawE0.ltb (read a) (read b) then 1 else 0 := by
  rw [←code_read a,←code_read b,strict_exact,read_code,read_code]

#print axioms read_code
#print axioms code_read
#print axioms rawLess_exact
#print axioms valid_exact
#print axioms strict_exact
#print axioms numeric_valid
#print axioms numeric_strict
end BeeperPA.Ordinal.Coding
