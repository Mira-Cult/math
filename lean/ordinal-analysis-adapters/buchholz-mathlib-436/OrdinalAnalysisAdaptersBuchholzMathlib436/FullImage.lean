import OrdinalAnalysisAdaptersBuchholzMathlib436.FullHorizon
set_option autoImplicit false
namespace ClassicalBuchholz.Full
open Ordinal Order Set
open scoped Ordinal
open ClassicalBuchholz.Indexed hiding Principal

theorem values_nil {t : Term (WithTop Nat)} (h : values t=[]) : t=.zero := by
  cases t with
  | zero => rfl
  | cons i a t => cases h

theorem principal_term_shape {t : Term (WithTop Nat)} (ht : SemNormal t)
    (h : Principal (value t)) : ∃ i a, t=.cons i a .zero := by
  cases t with
  | zero => exact False.elim (lt_irrefl _ h.1)
  | cons i a t =>
    have hh := principal_word_unique h (sem_word ht) (value_word _)
    change psi i (value a)::values t=[value (.cons i a t)] at hh
    have eq := values_nil (List.cons.inj hh).2
    exact ⟨i,a,by rw [eq]⟩

/-- A decreasing ordinal word of represented principals has one
represented term, using the original cons syntax and actual semantic
legality of its arguments. -/
theorem represent_word {l : List Ord} (hn : NormalWord l)
    (h : ∀ p∈l, ∃ t : Term (WithTop Nat), SemNormal t ∧ value t=p) :
    ∃ t : Term (WithTop Nat), SemNormal t ∧ values t=l := by
  induction l with
  | nil => exact ⟨.zero,trivial,rfl⟩
  | cons p l ih =>
    obtain ⟨a,ha,he⟩ := h p (by simp)
    have hap : Principal (value a) := he ▸ normal_head hn
    obtain ⟨i,b,rfl⟩ := principal_term_shape ha hap
    have hval : psi i (value b)=p := by simpa [value] using he
    obtain ⟨t,ht,hv⟩ := ih (normal_tail hn) (fun q hq => h q (List.mem_cons_of_mem _ hq))
    refine ⟨.cons i b t,⟨ha.1,ht,ha.2.2.1,?_⟩,?_⟩
    · rw [hv,hval]
      exact normal_head_bound hn
    · simp [values,hval,hv]

theorem C0_image {a y : Ord} (hy : y∈C a (some 0)) :
    ∃ t : Term (WithTop Nat), SemNormal t ∧ value t=y := by
  obtain ⟨n,hn⟩ := mem_C_iff.mp hy
  clear hy
  induction n generalizing y with
  | zero =>
    change y<marker 0 at hn
    simp only [marker,ite_true] at hn
    exact ⟨.zero,trivial,(lt_one_iff.mp hn).symm⟩
  | succ n ih =>
    rcases hn with (h|⟨l,hl,rfl⟩)|⟨x,u,hx,he,rfl⟩
    · exact ih h
    · obtain ⟨t,ht,he⟩ := represent_word hl (fun p hp => by
        obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
        exact ih q.property)
      refine ⟨t,ht,?_⟩
      rw [←value_word,he]
    · obtain ⟨t,ht,hv⟩ := ih x.property
      refine ⟨.cons u t .zero,⟨ht,trivial,?_,by simp [values]⟩,?_⟩
      · rw [hv]; exact he
      · simp [value,hv,psi]


theorem value_below_horizon {t : Term (WithTop Nat)} (ht : SemNormal t) : value t<omegaHorizon := by
  induction t with
  | zero => exact horizon_principal.1
  | cons i a t ia it =>
    have hpa : psi i (value a)<omegaHorizon := by
      cases i with
      | top => rw [show psi (⊤ : WithTop Nat) (value a)=psi none (value a) from rfl,top_psi (ia ht.1)]
               exact topValue_lt_horizon (ia ht.1)
      | coe i =>
        have h := psi_lt_next (some i) (value a)
        rw [next_some] at h
        exact h.trans ((finite_lt_omegaMarker _).trans omegaMarker_lt_horizon)
    exact horizon_principal.2 hpa (it ht.2.1)

theorem value_in_C0 {t : Term (WithTop Nat)} (ht : SemNormal t) : value t∈C omegaHorizon (some 0) := by
  induction t with
  | zero => exact C_base (markerFull_pos _)
  | cons i a t ia it =>
    have hh := C_cons_iff (a:=omegaHorizon) (v:=(0 : WithTop Nat)) (sem_word ht)
    simp only [wordValue_cons,value_word] at hh
    exact hh.mpr ⟨C_collapse (value_below_horizon ht.1) (ia ht.1) ht.2.2.1,it ht.2.1⟩

theorem low_interval {v : WithTop Nat} {a y : Ord} (hy : y<nextMarker v) :
    y∈C a v ↔ y<psi v a := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := mem_C_iff.mp h
    clear h
    induction n generalizing y with
    | zero => exact hn.trans_le (marker_le_psi v a)
    | succ n ih =>
      rcases hn with (hn|⟨l,hl,rfl⟩)|⟨x,u,hx,he,rfl⟩
      · exact ih hy hn
      · apply word_lt_principal (psi_principal v a)
        intro p hp
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        exact ih ((component_le_value hp).trans_lt hy) q.property
      · rcases lt_trichotomy (show WithTop Nat from u) v with hlt|eq|hgt
        · exact (psi_lt_next u x.val).trans_le
            ((next_le_marker hlt).trans (marker_le_psi v a))
        · have eq' : u = (show Index from v) := eq
          subst u
          exact psi_strict hx he
        · exact False.elim (hy.not_ge ((next_le_marker hgt).trans (marker_le_psi u x.val)))
  · exact below_psi_mem

def countableOuter : Term (WithTop Nat) → Prop
  | .zero => True
  | .cons i _ t => i = (0 : WithTop Nat) ∧ countableOuter t

theorem countable_outer_iff {t : Term (WithTop Nat)} (ht : SemNormal t) :
    countableOuter t ↔ value t<nextMarker (some 0) := by
  induction t with
  | zero => exact ⟨fun _=>by rw [next_some]; exact marker_pos _,fun _=>trivial⟩
  | cons i a t ia it =>
    constructor
    · rintro ⟨hi,ht'⟩
      have hp : psi i (value a)<nextMarker (some 0) := by
        rw [hi]; exact psi_lt_next _ _
      have htail := (it ht.2.1).1 ht'
      rw [next_some] at hp htail ⊢
      have hm : Principal (marker 1) :=
        markerFull_principal (some 1)
      exact hm.2 hp htail
    · intro h
      have hp : psi i (value a)<nextMarker (some 0) := le_self_add.trans_lt h
      have hi : i = (0 : WithTop Nat) := by
        by_contra he
        have hi' : (0 : WithTop Nat) < i := lt_of_le_of_ne (by exact bot_le) (Ne.symm he)
        exact hp.not_ge ((next_le_marker hi').trans (marker_le_psi i (value a)))
      exact ⟨hi,(it ht.2.1).2 (le_add_self.trans_lt h)⟩

abbrev CountableTerm := {t : Term (WithTop Nat) // Legal t ∧ countableOuter t}

noncomputable def fullBenchmark : Ord := psi (some 0) omegaHorizon

theorem countable_lt (t : CountableTerm) : value t.val<fullBenchmark := by
  have ht := semantic_of_legal t.property.1
  exact (low_interval ((countable_outer_iff ht).1 t.property.2)).1 (value_in_C0 ht)

theorem countable_surjective {a : Ord} (ha : a<fullBenchmark) :
    ∃ t : CountableTerm, value t.val=a := by
  obtain ⟨t,ht,he⟩ := C0_image (below_psi_mem ha)
  refine ⟨⟨t,legal_of_semantic ht,(countable_outer_iff ht).2 ?_⟩,he⟩
  exact he ▸ ha.trans (psi_lt_next _ _)

noncomputable def countableIso : CountableTerm ≃ {a : Ord // a<fullBenchmark} where
  toFun t := ⟨value t.val,countable_lt t⟩
  invFun a := Classical.choose (countable_surjective a.property)
  left_inv t := by
    apply Subtype.ext
    exact semantic_inj (semantic_of_legal (Classical.choose (countable_surjective (countable_lt t))).property.1)
      (semantic_of_legal t.property.1) (Classical.choose_spec (countable_surjective (countable_lt t)))
  right_inv a := Subtype.ext (Classical.choose_spec (countable_surjective a.property))

theorem countableIso_exact (a b : CountableTerm) :
    Indexed.LT a.val b.val ↔ (countableIso a).val < (countableIso b).val :=
  semantic_lt_iff (semantic_of_legal a.property.1) (semantic_of_legal b.property.1)

theorem countableWF : WellFounded (fun a b : CountableTerm=> Indexed.LT a.val b.val) :=
  (InvImage.wf (fun a : CountableTerm=>value a.val) wellFounded_lt).mono
    (fun a b h=> (semantic_lt_iff (semantic_of_legal a.property.1) (semantic_of_legal b.property.1)).mp h)

#print axioms countable_surjective
#print axioms countableIso_exact
#print axioms countableWF
end ClassicalBuchholz.Full
