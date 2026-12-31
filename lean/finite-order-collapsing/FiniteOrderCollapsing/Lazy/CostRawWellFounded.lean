import FiniteOrderCollapsing.Lazy.CostRawCompare
set_option autoImplicit false
namespace FiniteTrace.LazyFlat
open LazyMajorant StructuralMajorant OrdinalAnalysis
universe u
noncomputable section
open scoped Classical

/-- Exact cross comparator of support values, with no evaluation or
proof predicate in the comparison. -/
def supportCompare {A : RelationalOrder.{u}} {n m : Nat}
    (S : SupportAssignment A n) (T : SupportAssignment A m) (i j : Nat) : Ordering :=
  if A.lt (S.value i) (T.value j) then .lt
  else if S.value i=T.value j then .eq else .gt

theorem supportCompareCorrect {A : RelationalOrder.{u}} {n m : Nat}
    (S : SupportAssignment A n) (T : SupportAssignment A m) : CrossCorrect S T (supportCompare S T) := by
  constructor
  · intro i j _ _ h
    unfold supportCompare at h
    split at h
    · assumption
    · split at h <;> contradiction
  · intro i j _ _ h
    unfold supportCompare at h
    split at h
    · contradiction
    · split at h
      · assumption
      · contradiction

/-- An actual raw cost leaf label with a concrete assignment of its
finite support into A. Extra unused support may be present, which
only strengthens the host upper result; canonical labels additionally
require the existing covers guard. -/
structure SupportedRawPosition (A : RelationalOrder.{u}) (c : CostD) where
  n : Nat
  support : SupportAssignment A n
  path : Path
  terminal : Receipt
  checked : check n c path terminal=true

def SupportedRawPosition.decode {A : RelationalOrder.{u}} {c : CostD}
    (p : SupportedRawPosition A c) : (costPositionOrder A c).Carrier :=
  let h:=checkedDecode p.support p.checked
  ⟨Classical.choose h,(Classical.choose_spec h).2⟩

def SupportedRawPosition.lt {A : RelationalOrder.{u}} {c : CostD}
    (p q : SupportedRawPosition A c) : Prop :=
  StructuralTrace.pathCmp (supportCompare p.support q.support) (erase p.path) (erase q.path)=.lt

theorem SupportedRawPosition.decodeStrict {A : RelationalOrder.{u}} {c : CostD}
    {p q : SupportedRawPosition A c} (h : SupportedRawPosition.lt p q) :
    (costPositionOrder A c).lt p.decode q.decode :=
  actualRawStrict (supportCompareCorrect p.support q.support)
    (Classical.choose_spec (checkedDecode p.support p.checked)).1
    (Classical.choose_spec (checkedDecode q.support q.checked)).1
    (Classical.choose_spec (checkedDecode p.support p.checked)).2
    (Classical.choose_spec (checkedDecode q.support q.checked)).2 h

theorem actualRawPositionWF (A : RelationalOrder.{u}) (hA : WellFounded A.lt)
    {g m a} (d : Aperture.Tier.Native.CBV g [] m a) :
    WellFounded (fun p q : SupportedRawPosition A (.root (emit m)) => p.lt q) :=
  Subrelation.wf SupportedRawPosition.decodeStrict
    (InvImage.wf SupportedRawPosition.decode (typedCostPositionWF A hA d))

/-- The operator certificate's original typing checker is used, not
a separate proof roster or an assumed reader rank. -/
theorem admittedRawPositionWF (A : RelationalOrder.{u}) (hA : WellFounded A.lt)
    {g n : Nat} {e : OperatorCertificate.Cert} (h : OperatorCertificate.admitted g n e=true) :
    WellFounded (fun p q : SupportedRawPosition A (.root (emit (OperatorCertificate.source e))) => p.lt q) := by
  unfold OperatorCertificate.admitted at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨a,ha⟩:=Option.isSome_iff_exists.mp h.2
  exact actualRawPositionWF A hA (Classical.choice (OperatorCertificate.sound e ha))

#print axioms SupportedRawPosition.decodeStrict
#print axioms admittedRawPositionWF
end
end FiniteTrace.LazyFlat
