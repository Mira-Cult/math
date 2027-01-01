import VeblenOrdinals.OperationCoding

/-!
# Primitive-recursive comparison of values of arbitrary raw Veblen names

Search terms · Γ₀ | Veblen normal form | malformed ordinal expression |
primitive-recursive normalization | all-input semantic comparison

The ordered-sum hypothesis for structural comparison can be discharged
by evaluating the ternary expression with the two smart constructors.
Their published PR translations compose in one course-of-values table.
-/
set_option autoImplicit false
namespace VeblenNotation

def Raw.normalize : Raw → Raw
  | .zero => .zero
  | .add a b t => (a.normalize.applyVeblen b.normalize).plus t.normalize

theorem Raw.normalize_exact (x : Raw) :
    x.normalize.Normal ∧ x.normalize.value = x.value := by
  induction x with
  | zero => exact ⟨trivial, rfl⟩
  | add a b t ha hb ht =>
    have h := Raw.applyVeblen_exact ha.1 hb.1
    have k := Raw.plus_exact _ _ h.1 ht.1
    exact ⟨k.1, by rw [normalize, k.2, h.2, ha.2, hb.2, ht.2, value]⟩

theorem Raw.normalize_eq (x : Raw) (h : x.Normal) : x.normalize = x :=
  Raw.value_injective _ _ x.normalize_exact.1 h x.normalize_exact.2

def Raw.lessValue (x y : Raw) : Bool :=
  x.normalize.compare y.normalize == .lt

theorem Raw.lessValue_exact (x y : Raw) : x.lessValue y = true ↔ x.value < y.value := by
  rw [lessValue, beq_iff_eq, Raw.compare_exact _ _
    (Raw.normal_ordered x.normalize_exact.1) (Raw.normal_ordered y.normalize_exact.1),
    x.normalize_exact.2, y.normalize_exact.2]
  exact cmp_eq_lt_iff _ _

namespace Coding
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
open FiniteTrace.PRCourse

def normalizeStep : PR 2 :=
  chooseZero (.proj 0) .zero
    (two plusCode (two veblenCode (prev currentIndex) (prev currentArg)) (prev currentTail))

def normalizeCode : PR 1 := course normalizeStep

theorem normalize_add (a b t : Nat) :
    unary normalizeCode (encode a (encode b t)+1) =
      test plusCode (test veblenCode (unary normalizeCode a) (unary normalizeCode b))
        (unary normalizeCode t) := by
  rw [normalizeCode, courseCorrect]
  let q := encode a (encode b t)+1
  let tab := pack (values normalizeStep q)
  change test normalizeStep q tab = _
  unfold test normalizeStep
  simp only [runChoose, runTwo, PR.eval, cons, Fin.cases_zero]
  have ha : test currentIndex q tab < q := by rw [currentIndex_at]; exact index_smaller _ _ _
  have hb : test currentArg q tab < q := by rw [currentArg_at]; exact arg_smaller _ _ _
  have ht : test currentTail q tab < q := by rw [currentTail_at]; exact tail_smaller _ _ _
  change (if q = 0 then 0 else test plusCode
    (test veblenCode (test (prev currentIndex) q tab) (test (prev currentArg) q tab))
    (test (prev currentTail) q tab)) = _
  rw [ite_eq_right (Nat.succ_ne_zero _), prevCorrect _ _ _ ha, prevCorrect _ _ _ hb,
    prevCorrect _ _ _ ht, currentIndex_at, currentArg_at, currentTail_at]
  rfl

theorem normalize_exact (x : Raw) :
    unary normalizeCode (code x) = code x.normalize := by
  induction x with
  | zero => rw [code_zero, normalizeCode, courseCorrect]; rfl
  | add a b t ia ib it =>
    rw [code_add, normalize_add, ia, ib, it, veblen_exact, plus_exact, Raw.normalize]

def lessValueCode : PR 2 :=
  two strictCode (one normalizeCode (.proj 0)) (one normalizeCode (.proj 1))

theorem lessValue_exact (x y : Raw) :
    test lessValueCode (code x) (code y) = if x.lessValue y then 1 else 0 := by
  unfold test lessValueCode
  rw [runTwo, runOne, runOne]
  change test strictCode (unary normalizeCode (code x)) (unary normalizeCode (code y)) = _
  rw [normalize_exact, normalize_exact, strict_exact,
    (Raw.normalCheck_exact _).mpr x.normalize_exact.1,
    (Raw.normalCheck_exact _).mpr y.normalize_exact.1]
  simp [Raw.lessValue]

/-- The comparison guarded by validity cannot give the all-expression
meaning. The name 1 + ω is non-normal but denotes a positive ordinal. -/
def unsorted : Raw := .add .zero .zero (.add .zero (.add .zero .zero .zero) .zero)

theorem guardedMiss :
    test strictCode (code .zero) (code unsorted) = 0 ∧
    test lessValueCode (code .zero) (code unsorted) = 1 := by
  have h : unsorted.normalCheck = false := by
    simp [unsorted, Raw.normalCheck, Raw.onlyHead, Raw.compare]
  have k := (Raw.lessValue_exact .zero unsorted).mpr (Raw.value_pos _ _ _)
  rw [strict_exact, lessValue_exact, k, h]
  simp

end Coding
end VeblenNotation
