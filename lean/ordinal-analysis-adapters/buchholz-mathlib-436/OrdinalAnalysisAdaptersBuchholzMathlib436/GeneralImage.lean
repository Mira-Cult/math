import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralHorizon
set_option autoImplicit false
namespace ClassicalBuchholz.Generalized
open Ordinal Order Set
open scoped Ordinal
open ClassicalBuchholz.Indexed hiding Principal
variable {κ : Ord} [Countable (Index κ)] [Fact (0<κ)]
set_option linter.unusedSectionVars false
noncomputable def zeroTag (κ : Ord) [Fact (0<κ)] : Index κ := some (Ordinal.ToType.mk ⟨0,(Fact.out : 0<κ)⟩)
theorem zeroTag_value : indexValue (zeroTag κ)=0 := by
  simp [zeroTag,indexValue,Ordinal.ToType.toOrd]
theorem zeroTag_marker : markerFull (zeroTag κ)=1 := by simp [markerFull,zeroTag_value]
theorem zeroTag_next : nextMarker (zeroTag κ)=ω_ (1:Ord) := by simp [nextMarker,zeroTag_value]
theorem zeroTag_le (v : Index κ) : zeroTag κ≤v := by
  by_contra! h
  have e := indexValue_strict h
  rw [zeroTag_value] at e
  exact not_lt_zero e


theorem values_nil {t : Term (Index κ)} (h : values t=[]) : t=.zero := by
  cases t with
  | zero => rfl
  | cons i a t => cases h

theorem principal_term_shape {t : Term (Index κ)} (ht : SemNormal t)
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
    (h : ∀ p∈l, ∃ t : Term (Index κ), SemNormal t ∧ value t=p) :
    ∃ t : Term (Index κ), SemNormal t ∧ values t=l := by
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

theorem C0_image {a y : Ord} (hy : y∈C a (zeroTag κ)) :
    ∃ t : Term (Index κ), SemNormal t ∧ value t=y := by
  obtain ⟨n,hn⟩ := mem_C_iff.mp hy
  clear hy
  induction n generalizing y with
  | zero =>
    change y<markerFull (zeroTag κ) at hn
    rw [zeroTag_marker] at hn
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


theorem value_below_horizon {t : Term (Index κ)} (ht : SemNormal t) : value t<(generalHorizon κ) := by
  induction t with
  | zero => exact horizon_principal.1
  | cons i a t ia it =>
    have hpa : psi i (value a)<(generalHorizon κ) := by
      cases i with
      | none =>
        change psi (⊤ : Index κ) (value a)<generalHorizon κ
        rw [top_psi (ia ht.1)]
        exact topValue_lt_horizon (ia ht.1)
      | some i =>
        have h := psi_lt_next (some i : Index κ) (value a)
        have hm := next_le_marker (WithTop.coe_lt_top i)
        rw [top_marker] at hm
        exact (h.trans_le hm).trans topMarker_lt_horizon
    exact horizon_principal.2 hpa (it ht.2.1)

theorem value_in_C0 {t : Term (Index κ)} (ht : SemNormal t) : value t∈C (generalHorizon κ) (zeroTag κ) := by
  induction t with
  | zero => exact C_base (markerFull_pos _)
  | cons i a t ia it =>
    have hh := C_cons_iff (a:=(generalHorizon κ)) (v:=(zeroTag κ)) (sem_word ht)
    simp only [wordValue_cons,value_word] at hh
    exact hh.mpr ⟨C_collapse (value_below_horizon ht.1) (ia ht.1) ht.2.2.1,it ht.2.1⟩

theorem low_interval {v : Index κ} {a y : Ord} (hy : y<nextMarker v) :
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
      · rcases lt_trichotomy (show Index κ from u) v with hlt|eq|hgt
        · exact (psi_lt_next u x.val).trans_le
            ((next_le_marker hlt).trans (marker_le_psi v a))
        · have eq' : u = (show Index κ from v) := eq
          subst u
          exact psi_strict hx he
        · exact False.elim (hy.not_ge ((next_le_marker hgt).trans (marker_le_psi u x.val)))
  · exact below_psi_mem

def countableOuter : Term (Index κ) → Prop
  | .zero => True
  | .cons i _ t => i = (zeroTag κ) ∧ countableOuter t

theorem countable_outer_iff {t : Term (Index κ)} (ht : SemNormal t) :
    countableOuter t ↔ value t<nextMarker (zeroTag κ) := by
  induction t with
  | zero => exact ⟨fun _=>by rw [zeroTag_next]; exact omega_pos _,fun _=>trivial⟩
  | cons i a t ia it =>
    constructor
    · rintro ⟨hi,ht'⟩
      have hp : psi i (value a)<nextMarker (zeroTag κ) := by
        rw [hi]; exact psi_lt_next _ _
      have htail := (it ht.2.1).1 ht'
      rw [zeroTag_next] at hp htail ⊢
      have hm : Principal (ω_ (1:Ord)) := by
        refine ⟨omega_pos _,?_⟩
        rw [←omega_epsilon one_ne_zero,←omega0_opow_epsilon]
        exact isPrincipal_add_omega0_opow _
      exact hm.2 hp htail
    · intro h
      have hp : psi i (value a)<nextMarker (zeroTag κ) := le_self_add.trans_lt h
      have hi : i = (zeroTag κ) := by
        by_contra he
        have hi' : (zeroTag κ) < i := lt_of_le_of_ne (zeroTag_le i) (Ne.symm he)
        exact hp.not_ge ((next_le_marker hi').trans (marker_le_psi i (value a)))
      exact ⟨hi,(it ht.2.1).2 (le_add_self.trans_lt h)⟩

abbrev CountableTerm (κ : Ord) [Fact (0<κ)] := {t : Term (Index κ) // Legal t ∧ countableOuter t}

noncomputable def benchmark (κ : Ord) [Fact (0<κ)] [Countable (Index κ)] : Ord := psi (zeroTag κ) (generalHorizon κ)

theorem countable_lt (t : CountableTerm κ) : value t.val<(benchmark κ) := by
  have ht := semantic_of_legal t.property.1
  exact (low_interval ((countable_outer_iff ht).1 t.property.2)).1 (value_in_C0 ht)

theorem countable_surjective {a : Ord} (ha : a<(benchmark κ)) :
    ∃ t : CountableTerm κ, value t.val=a := by
  obtain ⟨t,ht,he⟩ := C0_image (below_psi_mem ha)
  refine ⟨⟨t,legal_of_semantic ht,(countable_outer_iff ht).2 ?_⟩,he⟩
  exact he ▸ ha.trans (psi_lt_next _ _)

noncomputable def countableIso : CountableTerm κ ≃ {a : Ord // a<(benchmark κ)} where
  toFun t := ⟨value t.val,countable_lt t⟩
  invFun a := Classical.choose (countable_surjective a.property)
  left_inv t := by
    apply Subtype.ext
    exact semantic_inj (semantic_of_legal (Classical.choose (countable_surjective (countable_lt t))).property.1)
      (semantic_of_legal t.property.1) (Classical.choose_spec (countable_surjective (countable_lt t)))
  right_inv a := Subtype.ext (Classical.choose_spec (countable_surjective a.property))

theorem countableIso_exact (a b : CountableTerm κ) :
    Indexed.LT a.val b.val ↔ (countableIso a).val < (countableIso b).val :=
  semantic_lt_iff (semantic_of_legal a.property.1) (semantic_of_legal b.property.1)

theorem countableWF : WellFounded (fun a b : CountableTerm κ=> Indexed.LT a.val b.val) :=
  (InvImage.wf (fun a : CountableTerm κ=>value a.val) wellFounded_lt).mono
    (fun a b h=> (semantic_lt_iff (semantic_of_legal a.property.1) (semantic_of_legal b.property.1)).mp h)

#print axioms countable_surjective
#print axioms countableIso_exact
#print axioms countableWF
end ClassicalBuchholz.Generalized
