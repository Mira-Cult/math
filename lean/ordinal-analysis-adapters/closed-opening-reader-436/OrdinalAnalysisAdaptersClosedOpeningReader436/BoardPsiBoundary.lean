import ParameterFreeReadersRank.FiniteCutCofinality
import OrdinalAnalysisAdaptersBuchholzMathlib436.OmegaBoundary
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz
open Ordinal ClassicalBuchholz

/-- The original reader's conventional countable-term order has exactly
    the independently defined ordinary finite-index union value. -/
noncomputable def countableSemanticIso :
    countableRelation ≃r (fun a b : unionBenchmark.ToType => a<b) where
  toEquiv := Equiv.ofBijective (fun a : CountableTerm =>
    Ordinal.ToType.mk ⟨unionValue a.val,unionValue_lt a⟩)
    ⟨fun a b e => unionValue_inj a b (congrArg Subtype.val (Ordinal.ToType.mk.injective e)),
      fun y => by
        obtain ⟨a,ha⟩ := unionValue_surjective (Ordinal.ToType.mk.symm y).property
        refine ⟨a,?_⟩
        apply Ordinal.ToType.mk.symm.injective
        rw [Ordinal.ToType.mk.symm_apply_apply]
        exact Subtype.ext ha⟩
  map_rel_iff' := by
    intro a b
    change Ordinal.ToType.mk (o:=unionBenchmark) ⟨unionValue a.val,unionValue_lt a⟩ <
      Ordinal.ToType.mk ⟨unionValue b.val,unionValue_lt b⟩ ↔ countableRelation a b
    rw [Ordinal.ToType.mk.lt_iff_lt]
    exact (unionValue_compare a b).symm

theorem countableOrdinaryBoundary : countableBuchholzOrdinal = ClassicalBuchholz.Full.psi (some 0) ClassicalBuchholz.Full.omegaMarker := by
  unfold countableBuchholzOrdinal
  rw [countableSemanticIso.ordinalType_congr,Ordinal.type_toType,ClassicalBuchholz.Full.union_eq_full]

#print axioms countableOrdinaryBoundary
end ParameterFreeReaders.Buchholz
