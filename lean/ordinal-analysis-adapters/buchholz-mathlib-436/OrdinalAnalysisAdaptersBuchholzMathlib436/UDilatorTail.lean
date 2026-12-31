import OrdinalAnalysisAdaptersBuchholzMathlib436.UAmbientCollapse
import OrdinalAnalysis.Operators
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace OrdinalAnalysis.BuchholzTail
open Ordinal Set
open scoped Ordinal Cardinal
open ClassicalBuchholz.URemainder OrdinalAnalysis.CountableCollapse
noncomputable section

def ordinalOrder (α : Ordinal.{0}) : RelationalOrder.{0} where
  Carrier := α.ToType
  lt := (·<·)
  irrefl := lt_irrefl
  trans := fun _ _ _=>LT.lt.trans
  total a b := by
    rcases lt_trichotomy a b with h|h|h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)
theorem ordinalOrderWF (α : Ordinal.{0}) : WellFounded (ordinalOrder α).lt := by
  change WellFounded (fun a b : α.ToType=>a<b)
  exact wellFounded_lt

abbrev ambientOrd : RelationalOrder.{0} := ordinalOrder (ω₁:Ordinal.{0})
def intoAmbient (β : OmegaOne) : RelationalEmbedding (ordinalOrder β.val) ambientOrd where
  embed x := Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm x).val,(show (Ordinal.ToType.mk.symm x).val<β.val from (Ordinal.ToType.mk.symm x).property).trans β.property⟩
  injective := by
    intro a b h
    have hh:=Ordinal.ToType.mk.injective h
    apply Ordinal.ToType.mk.symm.injective
    exact Subtype.ext (congrArg (fun x : OmegaOne=>x.val) hh)
  exact a b := by
    rw [show (ambientOrd.lt _ _ ↔ _) from Ordinal.ToType.mk.lt_iff_lt]
    exact Ordinal.ToType.mk.symm.lt_iff_lt

def tailSupport (F : OrderFunctor.{0}) (S : Capability.Operator.FiniteSupport F)
    (t : (F.obj ambientOrd).Carrier) : List OmegaOne :=
  (S.support ambientOrd t).map Ordinal.ToType.mk.symm

def CountablePreservation (F : OrderFunctor.{0}) : Prop :=
  ∀ A : RelationalOrder.{0}, Countable A.Carrier → Countable (F.obj A).Carrier

theorem tailCountable (F : OrderFunctor.{0}) (S : Capability.Operator.FiniteSupport F)
    (HC : CountablePreservation F) (β : OmegaOne) :
    Countable {t : (F.obj ambientOrd).Carrier // ∀ x∈tailSupport F S t,x.val<β.val} := by
  letI := HC (ordinalOrder β.val) (Cardinal.countable_toType_of_lt_omega_one β.property)
  let Sub := {t : (F.obj ambientOrd).Carrier // ∀ x∈tailSupport F S t,x.val<β.val}
  have pre (t : Sub) : ∃ l, (F.map (intoAmbient β)).embed l=t.val := by
    apply (S.range (intoAmbient β) t.val).mpr
    intro b hb
    have h : (Ordinal.ToType.mk.symm b).val<β.val := t.property _ (List.mem_map_of_mem hb)
    let a : (ordinalOrder β.val).Carrier := Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm b).val,h⟩
    refine ⟨a,?_⟩
    unfold intoAmbient
    change Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm a).val,_⟩=b
    apply (Ordinal.ToType.mk (o:=ω₁)).symm.injective
    rw [Ordinal.ToType.mk.symm_apply_apply]
    apply Subtype.ext
    exact congrArg (fun x : Set.Iio β.val=>x.val) (Ordinal.ToType.mk.symm_apply_apply (⟨(Ordinal.ToType.mk.symm b).val,h⟩ : Set.Iio β.val))
  let choose : Sub→(F.obj (ordinalOrder β.val)).Carrier := fun t=>Classical.choose (pre t)
  exact Function.Injective.countable (f:=choose) (by
    intro a b h
    apply Subtype.ext
    exact (Classical.choose_spec (pre a)).symm.trans
      ((congrArg (F.map (intoAmbient β)).embed h).trans (Classical.choose_spec (pre b))))

def combinedDilatorCollapse (F : OrderFunctor.{0}) (D : Capability.Operator.DilatorSpec F)
    (HC : CountablePreservation F) :
    ExtendedCollapse (fun x y : OmegaOne=>x.val<y.val) (tailSupport F D.support) (F.obj ambientOrd).lt :=
  ambientCollapse _ _ (D.preserves.wf _ (ordinalOrderWF _)) (tailCountable F D.support HC)

theorem combinedDilatorMarker (F : OrderFunctor.{0}) (D : Capability.Operator.DilatorSpec F)
    (HC : CountablePreservation F) :
    marker (leastExtended (combinedDilatorCollapse F D HC)
      (combinedWF 1 (by rw [omegaOneEqMarker];exact ClassicalBuchholz.marker_mono (by decide))
      (D.preserves.wf _ (ordinalOrderWF _))))=ClassicalBuchholz.unionBenchmark :=
  exactLeastMarker _ _
#print axioms combinedDilatorCollapse
#print axioms combinedDilatorMarker
end
end OrdinalAnalysis.BuchholzTail
