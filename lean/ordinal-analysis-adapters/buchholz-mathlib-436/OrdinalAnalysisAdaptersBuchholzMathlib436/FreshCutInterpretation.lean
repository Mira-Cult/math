import OrdinalAnalysisAdaptersBuchholzMathlib436.Image
import OrdinalAnalysisAdaptersBuchholzMathlib436.Horizon
import OrdinalAnalysis.Notation
import OrdinalAnalysis.Adapters

/-! Exact ordinary ordinal interpretation of each conventional fresh
finite-index Buchholz cut. The semantic ordinal is defined independently
as ψ₀(ε_(Ω_m+1)); no proof-theory calibration is inferred from this
notation identification. -/
set_option autoImplicit false
namespace ClassicalBuchholz
open Ordinal Order Set
open scoped Ordinal
open ParameterFreeReaders.Buchholz

theorem value_below_horizon {m : Nat} (hm : 0<m) {t : Term} (ht : SemNormal m t) :
    value m t<horizon m := by
  induction t with
  | zero => exact (marker_pos _).trans (marker_lt_horizon hm)
  | cons i a t ia it =>
    have ha := ia ht.2.1
    have htail := it ht.2.2.1
    have hp : psi m i (value m a)<horizon m := by
      by_cases h : i<m
      · exact (psi_lt_marker m i (value m a)).trans_le
          ((marker_mono (show i+1≤m by omega)).trans (marker_lt_horizon hm).le)
      · have eq : i=m := by have := ht.1; omega
        subst i
        rw [top_psi hm ha]
        exact topValue_lt_horizon hm ha
    exact (horizon_principal m).2 hp htail

theorem value_mem_horizon {m : Nat} (hm : 0<m) {t : Term} (ht : SemNormal m t) :
    value m t∈C m (horizon m) 0 := by
  induction t with
  | zero => exact C_zero _ _ _
  | cons i a t ia it =>
    have ha := ia ht.2.1
    have htail := it ht.2.2.1
    have hp := C_collapse ht.1 (value_below_horizon hm ht.2.1) ha ht.2.2.2.1
    have hs := (C_cons_iff (m:=m) (v:=0) (a:=horizon m) (sem_word ht)).2
      ⟨hp,by rwa [value_word]⟩
    rw [wordValue_cons,value_word] at hs
    exact hs

theorem bounded_of_letters (m : Nat) (t : Term)
    (h : ∀ p∈letters t, p.1≤m ∧ Bounded m p.2) : Bounded m t := by
  induction t with
  | zero => trivial
  | cons i a t ia it =>
    have hh := h (i,a) (by simp [letters])
    exact ⟨hh.1,hh.2,it (by intro p hp; exact h p (by simp [letters,hp]))⟩

theorem fresh_bounded {m : Nat} {t : Term} (ht : t∈({t | Legal t ∧ LT t (freshMarker m)} : Set Term)) :
    Bounded m t := by
  apply bounded_of_letters
  intro p hp
  obtain ⟨i,a⟩ := p
  rcases letter_below_single ht.1 ht.2 hp with h|⟨he,h⟩
  · change i<0 at h; omega
  · change i=0 at he
    subst i
    have hleg := letterLegal ht.1 hp
    exact ⟨Nat.zero_le _,boundedBelowHigher m a hleg.1 h (fun u hu => trans (hleg.2 u hu) h)⟩

theorem fresh_of_bounded {m : Nat} {t : Term} (ht : CountableWord t) (hb : Bounded m t) :
    LT t (freshMarker m) := by
  cases t with
  | zero => exact .zero
  | cons i a t =>
    have he := head_zero ht.2
    subst i
    obtain ⟨k,_,ha⟩ := towerCofinal m a hb.2.1
    exact ParameterFreeReaders.Buchholz.trans (.arg ha) (collapsedTowerBelow _ _)

theorem fresh_exact_syntax {m : Nat} {t : Term} :
    (Legal t ∧ LT t (freshMarker m)) ↔ CountableWord t ∧ Bounded m t :=
  ⟨fun h => ⟨fresh_below_countable m h,fresh_bounded h⟩,
    fun h => ⟨h.1.1,fresh_of_bounded h.1 h.2⟩⟩

theorem marker_one_principal : Principal (marker 1) := by
  refine ⟨marker_pos _,?_⟩
  rw [←marker_opow (show 0<1 by decide)]
  exact isPrincipal_add_omega0_opow _

theorem countable_value {m : Nat} {t : Term} (ht : SemNormal m t) (hc : LT t (D 1 .zero)) :
    value m t<marker 1 := by
  cases t with
  | zero => exact marker_pos _
  | cons i a t =>
    have he := head_zero hc
    subst i
    rw [←value_word]
    apply word_lt_principal marker_one_principal
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact psi_lt_marker m 0 (value m a)
    · exact (ht.2.2.2.2 _ hp).trans_lt (psi_lt_marker m 0 (value m a))

theorem countable_of_value {m : Nat} {t : Term} (ht : SemNormal m t)
    (h : value m t<marker 1) : CountableWord t := by
  refine ⟨(legal_of_semantic ht).1,?_⟩
  cases t with
  | zero => exact .zero
  | cons i a t =>
    have hi : i=0 := by
      by_contra hi
      have hh : marker 1 ≤ psi m i (value m a) :=
        (marker_mono (show 1 ≤ i by omega)).trans (marker_le_psi m i (value m a))
      have hv : psi m i (value m a)≤value m (.cons i a t) := le_self_add
      exact h.not_ge (hh.trans hv)
    subst i
    exact .index (by decide)

noncomputable def benchmark (m : Nat) : Ord := psi m 0 (horizon m)

theorem fresh_value_lt {m : Nat} (hm : 0<m) (t : FreshCut m) :
    value m t.val < benchmark m := by
  have hs := fresh_exact_syntax.mp t.property
  have ht := semantic_of_legal hs.1.1 hs.2
  exact (low_interval (countable_value ht hs.1.2)).1 (value_mem_horizon hm ht)

theorem fresh_surjective {m : Nat} {a : Ord} (ha : a<benchmark m) :
    ∃ t : FreshCut m, value m t.val=a := by
  obtain ⟨t,ht,he⟩ := C0_image (below_psi_mem ha)
  have hc := countable_of_value ht (he.symm ▸ ha.trans (psi_lt_marker m 0 (horizon m)))
  exact ⟨⟨t,fresh_exact_syntax.mpr ⟨hc,(legal_of_semantic ht).2⟩⟩,he⟩

theorem fresh_compare {m : Nat} (a b : FreshCut m) :
    LT a.val b.val ↔ value m a.val<value m b.val :=
  semantic_lt_iff (semantic_of_legal a.property.1 (fresh_bounded a.property))
    (semantic_of_legal b.property.1 (fresh_bounded b.property))

theorem fresh_injective {m : Nat} (a b : FreshCut m)
    (h : value m a.val=value m b.val) : a=b := by
  apply Subtype.ext
  exact semantic_inj (semantic_of_legal a.property.1 (fresh_bounded a.property))
    (semantic_of_legal b.property.1 (fresh_bounded b.property)) h

/-- The exact ordinary ordinal at the first uncountable marker horizon:
classical Bachmann–Howard / KP notation benchmark, in Buchholz's ψ
convention. -/
noncomputable def bachmannHoward : Ord := benchmark 1

end ClassicalBuchholz

namespace OrdinalAnalysisAdaptersBuchholzMathlib436
open OrdinalAnalysis ClassicalBuchholz ParameterFreeReaders.Buchholz

def semanticFreshOrder (m : Nat) : OrdinalAnalysis.Order Term :=
  ⟨fun t => Legal t ∧ LT t (freshMarker m),LT⟩

def semanticInterval (a : Ord) : OrdinalAnalysis.Order Ord :=
  ⟨fun b => b<a, (· < ·)⟩

noncomputable def freshOrdinalIso (m : Nat) (hm : 0<m) :
    Capability.Notation.OrderIsomorphism (semanticFreshOrder m) (semanticInterval (benchmark m)) where
  forward :=
    { embed := fun a => ⟨value m a.val,fresh_value_lt hm a⟩
      injective := fun a b h => fresh_injective a b (congrArg Subtype.val h)
      exact := fun a b => (fresh_compare a b).symm }
  inverse a := Classical.choose (fresh_surjective a.property)
  leftInverse a := fresh_injective _ _ (Classical.choose_spec (fresh_surjective (fresh_value_lt hm a)))
  rightInverse a := Subtype.ext (Classical.choose_spec (fresh_surjective a.property))

noncomputable def bachmannHowardIso :
    Capability.Notation.OrderIsomorphism (semanticFreshOrder 1) (semanticInterval bachmannHoward) :=
  freshOrdinalIso 1 (by decide)

#print axioms fresh_value_lt
#print axioms fresh_surjective
#print axioms freshOrdinalIso
#print axioms bachmannHowardIso
end OrdinalAnalysisAdaptersBuchholzMathlib436
