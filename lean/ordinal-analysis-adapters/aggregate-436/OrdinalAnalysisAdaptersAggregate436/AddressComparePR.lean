import OrdinalAnalysisAdaptersAggregate436.AddressCodes
import ArithmeticCoding.IndexedCourse
import ArithmeticCoding.Numeric
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis
open Aperture.Bridge Aperture.Code Aperture.KB
open Aperture.Batch (encode decode decoded)

def addrTag {n : Nat} (a : PR n) : PR n := one first (one pred a)
def addrPayload {n : Nat} (a : PR n) : PR n := one second (one pred a)
def addrChild₀ {n : Nat} (a : PR n) : PR n := one first (addrPayload a)
def addrChild₁ {n : Nat} (a : PR n) : PR n := one second (addrPayload a)

def addrPrev (a b : PR 2) : PR 2 :=
  lookupPrev (.proj 1) (.proj 0) (pair a b)

def addrLexStep (a b : PR 2) : PR 2 :=
  chooseZero (addrPrev (addrChild₀ a) (addrChild₀ b))
    (eqIf (addrChild₀ a) (addrChild₀ b) (addrPrev (addrChild₁ a) (addrChild₁ b)) .zero)
    (constant 1)

def addrCompareStep : PR 2 :=
  let a := one first (.proj 0)
  let b := one second (.proj 0)
  let ta := addrTag a
  let tb := addrTag b
  let ca := addrPayload a
  let cb := addrPayload b
  chooseZero a .zero (chooseZero b .zero
    (eqIf ta (constant 0)
      (eqIf tb (constant 0) (addrPrev ca cb) (eqIf tb (constant 1) (constant 1) .zero))
      (eqIf ta (constant 1) (eqIf tb (constant 1) (addrPrev ca cb) .zero)
        (eqIf ta (constant 2) (eqIf tb (constant 2) (addrLexStep a b) .zero)
          (eqIf ta (constant 3) (eqIf tb (constant 4) (constant 1) .zero)
            (eqIf ta (constant 4) (eqIf tb (constant 4) (addrLexStep a b) .zero)
              (eqIf ta (constant 5)
                (eqIf tb (constant 5)
                  (ltIf (addrChild₀ a) (addrChild₀ b) (constant 1)
                    (eqIf (addrChild₀ a) (addrChild₀ b) (addrPrev (addrChild₁ a) (addrChild₁ b)) .zero))
                  .zero) .zero)))))))

def addressComparePR : PR 2 :=
  one (coursePR addrCompareStep) (pair (.proj 0) (.proj 1))

/-- A strict child pair is earlier in the numeric course-of-values
table, using the actual shared Cantor pairing. -/
theorem codePairStrict {a b c d : Nat} (ha : a<c) (hb : b<d) :
    encode a b < encode c d := by
  unfold encode
  have q := triMono (a+b) (c+d) (by omega)
  omega

theorem addrCodeChildLeft (a : Address) : a.code<(.left a : Address).code := by
  have h := encodeGeRight 0 a.code
  simp [Address.code]; omega

theorem addrCodeChildRight (a : Address) : a.code<(.right a : Address).code := by
  have h := encodeGeRight 1 a.code
  simp [Address.code]; omega

theorem addrCodeChildProd (a b : Address) : a.code<(.product a b : Address).code ∧ b.code<(.product a b : Address).code := by
  have h := encodeGeRight 2 (encode a.code b.code)
  have ha := encodeGeLeft a.code b.code
  have hb := encodeGeRight a.code b.code
  simp [Address.code]; omega

theorem addrCodeChildExp (a b : Address) : a.code<(.expCons a b : Address).code ∧ b.code<(.expCons a b : Address).code := by
  have h := encodeGeRight 4 (encode a.code b.code)
  have ha := encodeGeLeft a.code b.code
  have hb := encodeGeRight a.code b.code
  simp [Address.code]; omega

theorem addrCodeChildIndexed (n : Nat) (a : Address) : a.code<(.indexed n a : Address).code := by
  have h := encodeGeRight 5 (encode n a.code)
  have ha := encodeGeRight n a.code
  simp [Address.code]; omega

def prevResult (time state a b : Nat) : Nat :=
  ((unpack state)[time-1-encode a b]?).getD 0

def lexiResult (prev : Nat→Nat→Nat) (a b c d : Nat) : Nat :=
  if prev a c=0 then if a=c then prev b d else 0 else 1

def addrStepResult (prev : Nat→Nat→Nat) (a b : Nat) : Nat :=
  if a=0 then 0 else if b=0 then 0 else
  let pa := decode (a-1)
  let pb := decode (b-1)
  let qa := decode pa.2
  let qb := decode pb.2
  if pa.1=0 then
    if pb.1=0 then prev pa.2 pb.2 else if pb.1=1 then 1 else 0
  else if pa.1=1 then
    if pb.1=1 then prev pa.2 pb.2 else 0
  else if pa.1=2 then
    if pb.1=2 then lexiResult prev qa.1 qa.2 qb.1 qb.2 else 0
  else if pa.1=3 then
    if pb.1=4 then 1 else 0
  else if pa.1=4 then
    if pb.1=4 then lexiResult prev qa.1 qa.2 qb.1 qb.2 else 0
  else if pa.1=5 then
    if pb.1=5 then if qa.1<qb.1 then 1 else if qa.1=qb.1 then prev qa.2 qb.2 else 0 else 0
  else 0

theorem addrCompareStepExact (time state : Nat) :
    test addrCompareStep time state =
      addrStepResult (prevResult time state) (decode time).1 (decode time).2 := by
  unfold test addrCompareStep addrStepResult addrLexStep addrPrev addrChild₀ addrChild₁ addrTag addrPayload prevResult
  simp only [runChoose,runEq,runLt,runConstant,runOne,runFirst,runSecond,runPred,
    PR.eval,cons,lookupPrevExact,runPair]
  simp [lexiResult]
  rfl

theorem Address.codeEq (a b : Address) : a.code=b.code ↔ a=b :=
  ⟨fun h=>codeInjective h,fun h=>congrArg code h⟩

theorem addrStepResultCorrect (a b : Address) (prev : Nat→Nat→Nat)
    (h : ∀ (x y : Address), x.code<a.code → y.code<b.code →
      prev x.code y.code = if x.before y then 1 else 0) :
    addrStepResult prev a.code b.code = if a.before b then 1 else 0 := by
  cases a <;> cases b <;> simp [addrStepResult,Address.code,decoded,Address.before,lexiResult]
  case left.left x y =>
    exact h x y (addrCodeChildLeft x) (addrCodeChildLeft y)
  case right.right x y =>
    exact h x y (addrCodeChildRight x) (addrCodeChildRight y)
  case product.product a b c d =>
    rw [h a c (addrCodeChildProd a b).1 (addrCodeChildProd c d).1,
      h b d (addrCodeChildProd a b).2 (addrCodeChildProd c d).2]
    simp only [Address.codeEq]
    cases a.before c <;> cases b.before d <;> simp
  case expCons.expCons a b c d =>
    rw [h a c (addrCodeChildExp a b).1 (addrCodeChildExp c d).1,
      h b d (addrCodeChildExp a b).2 (addrCodeChildExp c d).2]
    simp only [Address.codeEq]
    cases a.before c <;> cases b.before d <;> simp
  case indexed.indexed n a m b =>
    rw [h a b (addrCodeChildIndexed n a) (addrCodeChildIndexed m b)]
    by_cases h₁ : n<m <;> by_cases h₂ : n=m <;> simp [h₁,h₂]

theorem addrCourseCorrect (i : Nat) :
    ∀ a b : Address, encode a.code b.code=i →
      test addrCompareStep i (pack (valueTable addrCompareStep i))=
        if a.before b then 1 else 0 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro a b hi
    rw [addrCompareStepExact,←hi,decoded]
    apply addrStepResultCorrect
    intro x y hx hy
    have hlt := codePairStrict hx hy
    rw [hi] at hlt
    unfold prevResult
    rw [hi,unpack_pack,valueTableLookup _ _ _ hlt]
    exact ih _ hlt x y rfl

theorem addressComparePRExact (a b : Address) :
    test addressComparePR a.code b.code = if a.before b then 1 else 0 := by
  unfold addressComparePR test
  rw [runOne,runPair]
  change unary (coursePR addrCompareStep) (encode a.code b.code) = _
  rw [coursePRExact]
  exact addrCourseCorrect _ a b rfl

theorem addressComparePRNumeric {a b : Nat} {x y : Address}
    (ha : Address.decode a=some x) (hb : Address.decode b=some y) :
    test addressComparePR a b = if Address.numericBefore a b then 1 else 0 := by
  rw [←Address.decodeSound ha,←Address.decodeSound hb,Address.numericBeforeExact]
  exact addressComparePRExact x y

#print axioms addressComparePRExact
#print axioms addressComparePRNumeric
#print axioms addrCompareStepExact
end NativeLongAsk.OrderSemantic