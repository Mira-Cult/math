import PALogic.NumericSyntax
import ArithmeticCoding.ParametricCourse
import ArithmeticCoding.WordIndex
import ArithmeticCoding.PairingOrder
import ArithmeticCoding.Numeric

/-! Numerical term evaluation on the actual PALogic term codes and
packed finite environments, using the shared parameterized course table. -/
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.NumericSyntax
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB

def mulPR : PR 2 := .recN .zero (add (.proj 0) (.proj 2))
theorem mulExact (a b : Nat) : test mulPR a b = a*b := by
  induction a with
  | zero => exact (Nat.zero_mul b).symm
  | succ a ih =>
    change (add (.proj (0:Fin 3)) (.proj 2)).eval (cons (test mulPR a b) (cons a (cons b Fin.elim0))) = _
    rw [runAdd]
    change test mulPR a b + b = _
    rw [ih,Nat.succ_mul]

def termEvalStep : PR 3 :=
  let env := PR.proj (0:Fin 3)
  let i := PR.proj (1:Fin 3)
  let v := PR.proj (2:Fin 3)
  let k := one first i
  let arg := one second i
  let child := lookupPrev v i arg
  let l := lookupPrev v i (one first arg)
  let r := lookupPrev v i (one second arg)
  chooseZero k (two wordGetDPR arg env)
    (eqIf k (constant 1) .zero
      (eqIf k (constant 2) (inc child)
        (eqIf k (constant 3) (add l r)
          (eqIf k (constant 4) (two mulPR l r) .zero))))

def termEvalPR : PR 2 := paramCoursePR termEvalStep

def termEnv (w : Word) : Env := fun i => (w[i]?).getD 0

private theorem parentStrict (k x : Nat) (h : 0<k) : x < pair k x := by
  unfold pair encode
  have h' : 0 < tri (k+x) := by
    cases z : k+x with
    | zero => omega
    | succ n => simp [tri]
  omega

private theorem stepExact (e i : Nat) (w : Word) :
    step3 termEvalStep (pack w) i e =
      let k := (decode i).1
      let a := (decode i).2
      let s := unpack e
      let v j := (s[i-1-j]?).getD 0
      if k=0 then termEnv w a else if k=1 then 0 else if k=2 then v a+1
      else if k=3 then v (decode a).1 + v (decode a).2
      else if k=4 then v (decode a).1 * v (decode a).2 else 0 := by
  unfold step3 termEvalStep
  simp only [runChoose,runEq,runConstant,runOne,runFirst,runSecond,runTwo,runInc,runAdd,
    lookupPrevExact,mulExact]
  change (if (decode i).1=0 then test wordGetDPR (decode i).2 (pack w) else
    if (decode i).1=1 then 0 else if (decode i).1=2 then _ else _) = _
  rw [wordGetDExact]
  rfl

theorem termEvalExact (t : Term) (w : Word) :
    test termEvalPR (termCode t) (pack w) = t.eval (termEnv w) := by
  induction t with
  | var i => rw [termEvalPR,paramCoursePR_exact,stepExact,termCode,decoded]; rfl
  | zero => rw [termEvalPR,paramCoursePR_exact,stepExact,termCode,decoded]; rfl
  | succ t ih =>
    rw [termEvalPR,paramCoursePR_exact,stepExact,termCode,decoded]
    change ((unpack (pack (paramTable termEvalStep (pack w) (pair 2 (termCode t)))))[pair 2 (termCode t)-1-termCode t]?).getD 0 + 1 = _
    rw [unpack_pack,paramPrevious _ _ _ _ (parentStrict 2 (termCode t) (by decide))]
    exact congrArg (fun x => x+1) ih
  | add t u ih jh =>
    rw [termEvalPR,paramCoursePR_exact,stepExact,termCode,decoded]
    simp only [Nat.reduceEqDiff,↓reduceIte,decoded]
    let i := pair 3 (pair (termCode t) (termCode u))
    have ht : termCode t < i := Nat.lt_of_le_of_lt (encode_leLeft ..) (parentStrict 3 _ (by decide))
    have hu : termCode u < i := Nat.lt_of_le_of_lt (encode_leRight ..) (parentStrict 3 _ (by decide))
    change ((unpack (pack (paramTable termEvalStep (pack w) i)))[i-1-termCode t]?).getD 0 +
      ((unpack (pack (paramTable termEvalStep (pack w) i)))[i-1-termCode u]?).getD 0 = _
    rw [unpack_pack,paramPrevious _ _ _ _ ht,paramPrevious _ _ _ _ hu]
    rw [termEvalPR] at ih jh
    rw [ih,jh]
    rfl
  | mul t u ih jh =>
    rw [termEvalPR,paramCoursePR_exact,stepExact,termCode,decoded]
    simp only [Nat.reduceEqDiff,↓reduceIte,decoded]
    let i := pair 4 (pair (termCode t) (termCode u))
    have ht : termCode t < i := Nat.lt_of_le_of_lt (encode_leLeft ..) (parentStrict 4 _ (by decide))
    have hu : termCode u < i := Nat.lt_of_le_of_lt (encode_leRight ..) (parentStrict 4 _ (by decide))
    change ((unpack (pack (paramTable termEvalStep (pack w) i)))[i-1-termCode t]?).getD 0 *
      ((unpack (pack (paramTable termEvalStep (pack w) i)))[i-1-termCode u]?).getD 0 = _
    rw [unpack_pack,paramPrevious _ _ _ _ ht,paramPrevious _ _ _ _ hu]
    rw [termEvalPR] at ih jh
    rw [ih,jh]
    rfl

def canonicalEvalPR : PR 2 := two termEvalPR (one second (.proj 0)) (.proj 1)

theorem canonicalEvalExact (t : Term) (w : Word) :
    test canonicalEvalPR (encodeTerm t) (pack w) = t.eval (termEnv w) := by
  unfold canonicalEvalPR test
  rw [runTwo,runOne,runSecond]
  change test termEvalPR (decode (encodeTerm t)).2 (pack w) = _
  rw [encodeTerm,decoded,termEvalExact]

#print axioms canonicalEvalExact
end PALogic.Spec.PA.NumericSyntax
