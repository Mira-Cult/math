import OrdinalAnalysisAdaptersBuchholzMathlib436.FreshEffective
import OrdinalAnalysisAdaptersBuchholzMathlib436.AlphabetStability

/-! The exact finite-index union value as the supremum of the
independently defined ordinary ψ benchmarks. No identification with a
transfinite collapse alphabet is presumed. -/
set_option autoImplicit false
namespace ClassicalBuchholz
open Ordinal Order
open scoped Ordinal
open ParameterFreeReaders.Buchholz

theorem value_alphabet_stable {m M : Nat} (hm : 0<m) (hM : m≤M) {t : Term}
    (ht : SemNormal m t) : value m t=value M t := by
  induction t with
  | zero => rfl
  | cons i a t ia it =>
    have ha := value_below_horizon hm ht.2.1
    have he := (alphabet_stable hm hM (value m a) ha.le).2 i ht.1 (Or.inr ha)
    simp only [value]
    rw [←ia ht.2.1,←it ht.2.2.1,he]

noncomputable def unionValue (t : Term) : Ord := value (maxIndex t+1) t

theorem unionValue_eq {m : Nat} (hm : 0<m) {t : Term}
    (ht : Legal t) (hb : Bounded m t) : unionValue t=value m t := by
  let M := max (maxIndex t+1) m
  have h1 : maxIndex t+1≤M := Nat.le_max_left _ _
  have h2 : m≤M := Nat.le_max_right _ _
  calc
    unionValue t = value M t := value_alphabet_stable (by omega) h1
      (semantic_of_legal ht (bounded_mono t (Nat.le_succ _) (maxIndex_bounded t)))
    _ = value m t := (value_alphabet_stable hm h2 (semantic_of_legal ht hb)).symm

noncomputable def unionBenchmark : Ord := ⨆ n : Nat, benchmark (n+1)

theorem unionValue_lt (t : CountableTerm) : unionValue t.val<unionBenchmark := by
  let m := maxIndex t.val+1
  have hb : Bounded m t.val := bounded_mono t.val (Nat.le_succ _) (maxIndex_bounded _)
  let hf : FreshCut m := ⟨t.val,fresh_exact_syntax.mpr ⟨t.property,hb⟩⟩
  change value (maxIndex t.val+1) t.val < (⨆ n : Nat, benchmark (n+1))
  exact (fresh_value_lt (by omega) hf).trans_le (Ordinal.le_iSup (fun n : Nat => benchmark (n+1)) (maxIndex t.val))

theorem unionValue_surjective {a : Ord} (ha : a<unionBenchmark) :
    ∃ t : CountableTerm, unionValue t.val=a := by
  obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp ha
  obtain ⟨t,ht⟩ := fresh_surjective hn
  exact ⟨⟨t.val,fresh_below_countable (n+1) t.property⟩,
    (unionValue_eq (Nat.zero_lt_succ _) t.property.1 (fresh_bounded t.property)).trans ht⟩

theorem unionValue_compare (a b : CountableTerm) :
    LT a.val b.val ↔ unionValue a.val<unionValue b.val := by
  let m := max (maxIndex a.val) (maxIndex b.val)+1
  have ha := bounded_mono a.val (show maxIndex a.val≤m by unfold m; omega) (maxIndex_bounded _)
  have hb := bounded_mono b.val (show maxIndex b.val≤m by unfold m; omega) (maxIndex_bounded _)
  rw [unionValue_eq (by unfold m; omega) a.property.1 ha,unionValue_eq (by unfold m; omega) b.property.1 hb]
  exact semantic_lt_iff (semantic_of_legal a.property.1 ha) (semantic_of_legal b.property.1 hb)

theorem unionValue_inj (a b : CountableTerm) (he : unionValue a.val=unionValue b.val) : a=b := by
  apply Subtype.ext
  rcases trichotomy a.val b.val with h|h|h
  · exact False.elim ((unionValue_compare a b).1 h |>.ne he)
  · exact h
  · exact False.elim ((unionValue_compare b a).1 h |>.ne he.symm)

end ClassicalBuchholz

namespace OrdinalAnalysisAdaptersBuchholzMathlib436
open OrdinalAnalysis OrdinalAnalysis.Adapters ClassicalBuchholz
open ParameterFreeReaders.Buchholz OrdinalAnalysisAdaptersParameterFree436

noncomputable def countableOrdinaryIso :
    Capability.Notation.OrderIsomorphism countableNotation.order (semanticInterval unionBenchmark) where
  forward :=
    { embed := fun a => ⟨unionValue (countableIso.forward.embed a).val,unionValue_lt (countableIso.forward.embed a)⟩
      injective := fun a b h => countableIso.forward.injective _ _
        (unionValue_inj _ _ (congrArg Subtype.val h))
      exact := fun a b => (unionValue_compare (countableIso.forward.embed a) (countableIso.forward.embed b)).symm.trans
        (countableIso.forward.exact a b) }
  inverse a := countableIso.inverse (Classical.choose (unionValue_surjective a.property))
  leftInverse a := by
    apply countableIso.forward.injective
    change countableIso.forward.embed
      (countableIso.inverse (Classical.choose (unionValue_surjective (unionValue_lt (countableIso.forward.embed a))))) =
        countableIso.forward.embed a
    rw [countableIso.rightInverse]
    exact unionValue_inj _ _ (Classical.choose_spec (unionValue_surjective (unionValue_lt (countableIso.forward.embed a))))
  rightInverse a := by
    apply Subtype.ext
    change unionValue (countableIso.forward.embed (countableIso.inverse
      (Classical.choose (unionValue_surjective a.property)))).val=a.val
    rw [countableIso.rightInverse]
    exact Classical.choose_spec (unionValue_surjective a.property)

noncomputable instance countableProvidesOrdinaryIso : Provides countableProfile
    (fun N => Capability.Notation.OrderIsomorphism N.order (semanticInterval unionBenchmark)) :=
  provide _ _ countableOrdinaryIso

#print axioms value_alphabet_stable
#print axioms unionValue_surjective
#print axioms countableOrdinaryIso
end OrdinalAnalysisAdaptersBuchholzMathlib436
