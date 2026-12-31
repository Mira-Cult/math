import Mathlib.SetTheory.Ordinal.Basic
import CollapsingOrdinals.Boundary
set_option autoImplicit false
namespace OrdinalAnalysis.OrdinaryLeastCollapse
open Ordinal Set
universe u v

/-- An ordinary collapse known to exist on a fixed ordinal. The label
order is independently well-founded. -/
structure Input (Arg : Type u) (o : Ordinal.{v}) where
  lt : Arg→Arg→Prop
  wf : WellFounded lt
  support : Arg→List (Set.Iio o)
  theta : Arg→Set.Iio o
  supportBelow : ∀ a x, x∈support a→x.val<(theta a).val
  compareBelow : ∀ a b, lt a b→(∀ x∈support a,x.val<(theta b).val)→(theta a).val<(theta b).val

namespace Input
variable {Arg : Type u} {o : Ordinal.{v}} (C : Input Arg o)
noncomputable section
def Bound (a : Arg) := {x : Set.Iio o // x.val≤(C.theta a).val}
def candidates (a : Arg) (rec : ∀ b, C.lt b a→C.Bound b) : Set (Ordinal.{v}) :=
  {β | β<o ∧ (∀ x∈C.support a,x.val<β) ∧
    ∀ b (h : C.lt b a), (∀ x∈C.support b,x.val<β)→(rec b h).val.val<β}
theorem oldCandidate (a : Arg) (rec : ∀ b, C.lt b a→C.Bound b) :
    (C.theta a).val∈C.candidates a rec := by
  refine ⟨(C.theta a).property,C.supportBelow a,?_⟩
  intro b h hb
  exact (rec b h).property.trans_lt (C.compareBelow _ _ h hb)
def lowerStep (a : Arg) (rec : ∀ b, C.lt b a→C.Bound b) : C.Bound a := by
  let S:=C.candidates a rec
  have h := csInf_mem (s:=S) ⟨(C.theta a).val,C.oldCandidate a rec⟩
  exact ⟨⟨sInf S,h.1⟩,csInf_le' (s:=S) (C.oldCandidate a rec)⟩
def lower (a : Arg) : C.Bound a := C.wf.fix (C.lowerStep) a
def leastTheta (a : Arg) : Set.Iio o := (C.lower a).val

theorem lower_eq (a : Arg) : C.lower a=C.lowerStep a (fun b _=>C.lower b) :=
  WellFounded.fix_eq _ _ _
theorem theta_eq (a : Arg) : (C.leastTheta a).val=sInf (C.candidates a (fun b _=>C.lower b)) := by
  unfold leastTheta
  rw [C.lower_eq]
  rfl
theorem theta_mem (a : Arg) : (C.leastTheta a).val∈C.candidates a (fun b _=>C.lower b) := by
  rw [C.theta_eq]
  exact csInf_mem ⟨(C.theta a).val,C.oldCandidate _ _⟩
theorem leastSupport (a : Arg) (x : Set.Iio o) (h : x∈C.support a) :
    x.val<(C.leastTheta a).val := (C.theta_mem a).2.1 x h
theorem leastCompare (a b : Arg) (h : C.lt a b) (hs : ∀ x∈C.support a,x.val<(C.leastTheta b).val) :
    (C.leastTheta a).val<(C.leastTheta b).val := (C.theta_mem b).2.2 a h hs
theorem leastBound (a : Arg) (β : Set.Iio o)
    (ha : ∀ x∈C.support a,x.val<β.val)
    (hb : ∀ b, C.lt b a→(∀ x∈C.support b,x.val<β.val)→(C.leastTheta b).val<β.val) :
    (C.leastTheta a).val≤β.val := by
  rw [C.theta_eq]
  exact csInf_le' (s:=C.candidates a _) ⟨β.property,ha,hb⟩

#print axioms leastSupport
#print axioms leastCompare
#print axioms leastBound
def boundary (transA : ∀ a b c, C.lt a b→C.lt b c→C.lt a c) :
    CollapseBoundary.Collapse Arg (Set.Iio o) where
  ltA := C.lt
  ltO a b := a.val<b.val
  wfA := C.wf
  wfO := InvImage.wf Subtype.val Ordinal.lt_wf
  transA := transA
  transO _ _ _ := LT.lt.trans
  asymmO _ _ := lt_asymm
  support := C.support
  psi := C.leastTheta
  supportBelow := C.leastSupport
  collapseBelow := C.leastCompare
  least a β h hs := by
    rcases lt_or_eq_of_le (C.leastBound a β h hs) with h|h
    · exact .inl h
    · exact .inr (Subtype.ext h)
#print axioms boundary
end
end Input
end OrdinalAnalysis.OrdinaryLeastCollapse
