import OrdinalAnalysis.Families
import OrdinalAnalysis.Operational

set_option autoImplicit false
namespace OrdinalAnalysis

open Operational
universe u v w

/-! Canonical resource capability contracts. The individual obligations are independently instantiable. -/

abbrev Capability.Resource.TraceCostUpper {S : Signature} (T : Target S) (cost : List (Label S) → Nat) (admissible : Nat → S.View → List (Label S) → S.View → Prop) (bound : Nat → Nat) : Prop :=
  ∀ n x ls y, Trace T x ls y → admissible n x ls y → cost ls ≤ bound n

theorem Capability.Resource.bound_ofAccountingSpec {S : Signature} {T : Target S} {cost : List (Label S) → Nat} {admissible : Nat → S.View → List (Label S) → S.View → Prop} (A : AccountingSpec T cost admissible) : Capability.Resource.TraceCostUpper T cost admissible A.bound :=
  A.upper

abbrev Capability.Resource.TraceCostAttained {S : Signature} (T : Target S) (cost : List (Label S) → Nat) (admissible : Nat → S.View → List (Label S) → S.View → Prop) (bound : Nat → Nat) : Prop :=
  ∀ n, ∃ x ls y, Trace T x ls y ∧ admissible n x ls y ∧ cost ls = bound n

theorem Capability.Resource.attains_ofSharpAccounting {S : Signature} {T : Target S} {cost : List (Label S) → Nat} {admissible : Nat → S.View → List (Label S) → S.View → Prop} {A : AccountingSpec T cost admissible} (H : SharpAccounting A) : Capability.Resource.TraceCostAttained T cost admissible A.bound :=
  H.attained

abbrev Capability.Resource.HistoryCostUpper {Input History : Type} (admitted : Input → History → Prop) (cost : History → Nat) (bound : Input → Nat) : Prop :=
  ∀ n h, admitted n h → cost h ≤ bound n

theorem Capability.Resource.upper_ofHistoryAccounting {Input History : Type} {admitted : Input → History → Prop} {cost : History → Nat} (A : HistoryAccounting admitted cost) : Capability.Resource.HistoryCostUpper admitted cost A.bound :=
  A.upper

abbrev Capability.Resource.HistoryCostAttained {Input History : Type} (admitted : Input → History → Prop) (cost : History → Nat) (bound : Input → Nat) : Prop :=
  ∀ n, ∃ h, admitted n h ∧ cost h = bound n

theorem Capability.Resource.attains_ofSharpHistoryAccounting {Input History : Type} {admitted : Input → History → Prop} {cost : History → Nat} {A : HistoryAccounting admitted cost} (H : SharpHistoryAccounting A) : Capability.Resource.HistoryCostAttained admitted cost A.bound :=
  H.attained

theorem Capability.Resource.width_ofResourceReduction {Proof : Type u} {State : Type v} {F : RuleFamily Nat State} {admitted : Proof → Prop} {resource width : Proof → Nat} {bound : Nat → Nat} {launch : Proof → State} {sourceStep : Proof → State → State → Prop} (R : Capability.Reduction.ResourceReduction F admitted resource width bound launch sourceStep) :
    Capability.Resource.StaticWidth admitted resource width bound := R.static

end OrdinalAnalysis
