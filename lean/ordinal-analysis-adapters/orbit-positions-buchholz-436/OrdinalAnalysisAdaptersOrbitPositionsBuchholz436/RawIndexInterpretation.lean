import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralInterpretation
import OrdinalAnalysisAdaptersOrbitPositions436.PositionCollapse
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open ClassicalBuchholz Indexed Generalized
open Ordinal
noncomputable section
abbrev TagCarrier (I : Index) := {i : Nat // I.valid i=true}

/-- Exact order isomorphism of admitted raw tags; invalid numerical
names are explicitly ignored. -/
structure OrdinalTags (I : Index) (κ : Ord) where
  equiv : TagCarrier I ≃ Generalized.Index κ
  beforeExact : ∀ a b : TagCarrier I, I.before a.val b.val=true ↔ equiv a<equiv b
  bottomValid : I.valid I.bottom=true
  topValid : I.valid I.top=true

variable {I : Index} {κ : Ord} (A : OrdinalTags I κ)
def label (i : Nat) : Generalized.Index κ :=
  if h : I.valid i=true then A.equiv ⟨i,h⟩ else ⊤
def number (i : Generalized.Index κ) : Nat := (A.equiv.symm i).val

theorem label_num (i : Generalized.Index κ) : label A (number A i)=i := by
  simp [number,label,(A.equiv.symm i).property]

theorem number_label (i : Nat) (h : I.valid i=true) : number A (label A i)=i := by
  simp [label,h,number]

theorem label_before {i j : Nat} (hi : I.valid i=true) (hj : I.valid j=true) :
    I.before i j=true ↔ label A i<label A j := by
  simpa [label,hi,hj] using A.beforeExact ⟨i,hi⟩ ⟨j,hj⟩

theorem label_eq {i j : Nat} (hi : I.valid i=true) (hj : I.valid j=true) :
    label A i=label A j ↔ i=j := by
  constructor
  · intro h
    exact (number_label A i hi).symm.trans ((congrArg (number A) h).trans (number_label A j hj))
  · intro h
    rw [h]

def ordinalTerm : RawTerm → Indexed.Term (Generalized.Index κ)
  | .zero => .zero
  | .cons i a t => .cons (label A i) (ordinalTerm a) (ordinalTerm t)

def numericTerm : Indexed.Term (Generalized.Index κ) → RawTerm
  | .zero => .zero
  | .cons i a t => .cons (number A i) (numericTerm a) (numericTerm t)

theorem numericLabels (t : Indexed.Term (Generalized.Index κ)) : rawLabels I (numericTerm A t) := by
  induction t with
  | zero => trivial
  | cons i a t ha ht=> exact ⟨(A.equiv.symm i).property,ha,ht⟩

theorem ordinal_numeric (t : Indexed.Term (Generalized.Index κ)) :
    ordinalTerm A (numericTerm A t)=t := by
  induction t <;> simp_all [ordinalTerm,numericTerm,label_num]

theorem numeric_ordinal (t : RawTerm) (ht : rawLabels I t) :
    numericTerm A (ordinalTerm A t)=t := by
  induction t with
  | zero=>rfl
  | cons i a t ha htail =>
    simp [numericTerm,ordinalTerm,number_label A i ht.1,ha ht.2.1,htail ht.2.2]

theorem ordinal_eq (a b : RawTerm) (ha : rawLabels I a) (hb : rawLabels I b) :
    ordinalTerm A a=ordinalTerm A b ↔ a=b := by
  constructor
  · intro h
    exact (numeric_ordinal A a ha).symm.trans ((congrArg (numericTerm A) h).trans (numeric_ordinal A b hb))
  · intro h
    rw [h]

theorem idx_cons_iff {i j : Generalized.Index κ}
    {a b t u : Indexed.Term (Generalized.Index κ)} :
    Indexed.LT (.cons i a t) (.cons j b u) ↔
      i<j ∨ (i=j ∧ (Indexed.LT a b ∨ (a=b ∧ Indexed.LT t u))) := by
  constructor
  · intro h
    cases h with
    | index h => exact Or.inl h
    | arg h => exact Or.inr ⟨rfl,Or.inl h⟩
    | tail h => exact Or.inr ⟨rfl,Or.inr ⟨rfl,h⟩⟩
  · rintro (h|⟨rfl,h|⟨rfl,h⟩⟩)
    · exact .index h
    · exact .arg h
    · exact .tail h

theorem ordinal_before (a b : RawTerm) (ha : rawLabels I a) (hb : rawLabels I b) :
    rawBefore I a b=true ↔ Indexed.LT (ordinalTerm A a) (ordinalTerm A b) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp [rawBefore,ordinalTerm,Indexed.irrefl]
    | cons j b t => simp [rawBefore,ordinalTerm]; exact Indexed.LT.zero
  | cons i a t ia it =>
    cases b with
    | zero =>
      simp [rawBefore,ordinalTerm]
      intro h
      cases h
    | cons j b u =>
      simp only [rawBefore,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ordinalTerm]
      rw [idx_cons_iff,←label_before A ha.1 hb.1,label_eq A ha.1 hb.1,
        ←ia b ha.2.1 hb.2.1,ordinal_eq A a b ha.2.1 hb.2.1,←it u ha.2.2 hb.2.2]


end
end NativeLongAsk.OrderSemantic.OrbitPosition
