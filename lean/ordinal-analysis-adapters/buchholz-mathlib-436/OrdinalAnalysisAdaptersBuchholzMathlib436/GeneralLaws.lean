import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralAlphabet
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ClassicalBuchholz.Generalized
open Ordinal Order Cardinal Set
open scoped Ordinal Cardinal
variable {κ : Ord} [Countable (Index κ)]

theorem indexValue_strict : StrictMono (indexValue (κ:=κ)) := by
  intro u v h
  cases u with
  | none => exact False.elim (not_top_lt h)
  | some u =>
    cases v with
    | none => exact u.toOrd.property
    | some v =>
      exact Ordinal.ToType.mk.symm.lt_iff_lt.mpr (WithTop.coe_lt_coe.mp h)

theorem next_le_marker {u v : Index κ} (h : u < v) : nextMarker u≤markerFull v := by
  have e := indexValue_strict h
  have hv : indexValue v≠0 := ne_of_gt (zero_le.trans_lt e)
  unfold nextMarker markerFull
  rw [ite_eq_right hv]
  exact omega_le_omega.mpr ((add_one_le_iff).2 e)

theorem marker_mono_full {u v : Index κ} (h : u≤v) : markerFull u≤markerFull v := by
  rcases lt_or_eq_of_le h with hh|rfl
  · apply le_trans _ (next_le_marker hh)
    unfold markerFull nextMarker
    split
    · exact one_lt_omega0.le.trans (by simpa using omega_le_omega.mpr (show (0:Ord)≤ indexValue u+1 from zero_le))
    · exact omega_le_omega.mpr (le_self_add)
  · exact le_rfl

theorem psi_strict {v : Index κ} {a b : Ord} (h : a<b) (ha : a∈C a v) :
    psi v a<psi v b := by
  apply lt_of_le_of_ne (psi_mono h.le v)
  intro he
  have hmem : psi v a∈C b v := C_collapse h (C_mono h.le v ha) ha
  rw [he] at hmem
  exact psi_missing v b hmem

theorem omega_epsilon {a : Ord} (ha : a≠0) : ε_ (ω_ a)=ω_ a := by
  apply le_antisymm
  · apply ((isNormal_veblen 1).le_iff_forall_le (Cardinal.isSuccLimit_omega _)).2
    intro b hb
    exact (epsilon_lt_omega_of_lt_omega ha hb).le
  · exact right_le_veblen _ _

theorem markerFull_principal (v : Index κ) : Principal (markerFull v) := by
  refine ⟨markerFull_pos v,?_⟩
  unfold markerFull
  split
  · simp
  · rename_i he
    rw [←omega_epsilon he,←omega0_opow_epsilon]
    exact isPrincipal_add_omega0_opow _

theorem psi_zero (v : Index κ) : psi v 0 = markerFull v := by
  apply le_antisymm _ (marker_le_psi v 0)
  apply csInf_le' (s := (C 0 v)ᶜ)
  intro h
  obtain ⟨n,hn⟩ := mem_C_iff.mp h
  have aux : ∀ n (y : Ord), y∈stage 0 (fun b _=>C b) v n → y<markerFull v := by
    intro n
    induction n with
    | zero => intro y hy; exact hy
    | succ n ih =>
      intro y hy
      rcases hy with (hy|⟨l,_,rfl⟩)|⟨x,u,hx,_,_⟩
      · exact ih _ hy
      · apply word_lt_principal (markerFull_principal v)
        intro p hp
        obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
        exact ih _ q.property
      · exact False.elim (not_lt_zero hx)
  exact (lt_irrefl _ (aux n _ hn))
theorem psi_principal (v : Index κ) (a : Ord) : Principal (psi v a) := by
  have hpos : 0<psi v a := (markerFull_pos v).trans_le (marker_le_psi v a)
  obtain ⟨l,hl,he⟩ := word_exists (psi v a)
  by_cases h : ∃ p : Ord, l=[p]
  · obtain ⟨p,rfl⟩ := h
    have hep : p=psi v a := by simpa using he
    rw [←hep]
    exact normal_head hl
  · exfalso
    apply psi_missing v a
    rw [←he]
    apply C_word hl
    intro p hp
    exact below_psi_mem (he ▸ word_component_lt hl (fun p h' => h ⟨p,h'⟩) hp)

/-- Every word in C has all its canonical principal components in C. -/
theorem C_components {v : Index κ} {a : Ord} {l : List Ord} (hl : NormalWord l)
    (h : wordValue l∈C a v) : ∀ p∈l, p∈C a v := by
  obtain ⟨n,hn⟩ := mem_C_iff.mp h
  clear h
  induction n generalizing l with
  | zero =>
    intro p hp
    exact C_base ((component_le_value hp).trans_lt hn)
  | succ n ih =>
    rcases hn with (hn|⟨r,hr,he⟩)|⟨x,u,hx,he,heq⟩
    · exact ih hl hn
    · have eq := word_unique hl hr he.symm
      rw [eq]
      intro p hp
      obtain ⟨q,hq,heq⟩ := List.mem_map.mp hp
      rw [←heq]
      exact mem_C_iff.mpr ⟨n,q.property⟩
    · have hl' := principal_word_unique (psi_principal u x.val) hl heq
      rw [hl']
      intro p hp
      have ep : p=psi u x.val := by simpa using hp
      rw [ep]
      exact C_collapse hx (mem_C_iff.mpr ⟨n,x.property⟩) he

theorem principal_provenance {v : Index κ} {a y : Ord}
    (hy : Principal y) (hb : markerFull v≤y) (hc : y∈C a v) :
    ∃ u : Index κ, ∃ x<a, x∈C a v ∧ x∈C x u ∧ y=psi u x := by
  obtain ⟨n,hn⟩ := mem_C_iff.mp hc
  induction n with
  | zero => exact False.elim (hb.not_gt hn)
  | succ n ih =>
    rcases hn with (hn|⟨l,hl,he⟩)|⟨x,u,hx,hxx,he⟩
    · exact ih hn
    · have hsingle := principal_word_unique hy hl he
      have hm : y∈l.map Subtype.val := by rw [hsingle]; simp
      obtain ⟨p,_,hpy⟩ := List.mem_map.mp hm
      exact ih (hpy ▸ p.property)
    · exact ⟨u,x.val,hx,mem_C_iff.mpr ⟨n,x.property⟩,hxx,he⟩

theorem psi_injective_eligible {u v : Index κ} {a b : Ord} 
    (ha : a∈C a u) (hb : b∈C b v) (h : psi u a=psi v b) :
    u=v ∧ a=b := by
  have he : u=v := by
    rcases lt_trichotomy u v with ht|eq|ht
    · have hlt := (psi_lt_next u a).trans_le
          ((next_le_marker ht).trans (marker_le_psi v b))
      exact False.elim (hlt.ne h)
    · exact eq
    · have hlt := (psi_lt_next v b).trans_le
          ((next_le_marker ht).trans (marker_le_psi u a))
      exact False.elim (hlt.ne h.symm)
  subst v
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy a b with ht|eq|ht
  · exact False.elim ((psi_strict ht ha).ne h)
  · exact eq
  · exact False.elim ((psi_strict ht hb).ne h.symm)

theorem psi_mem_iff {u v : Index κ} {a x : Ord} 
    (he : x∈C x u) : psi u x∈C a v ↔ u<v ∨ (x<a ∧ x∈C a v) := by
  constructor
  · intro hc
    by_cases hlt : u < v
    · exact Or.inl hlt
    · have hb : markerFull v≤psi u x := (marker_mono_full (le_of_not_gt hlt)).trans (marker_le_psi u x)
      obtain ⟨w,y,hy,hyC,hyE,heq⟩ := principal_provenance (psi_principal u x) hb hc
      obtain ⟨rfl,rfl⟩ := psi_injective_eligible he hyE heq
      exact Or.inr ⟨hy,hyC⟩
  · rintro (hlt|⟨hlt,hC⟩)
    · exact C_base ((psi_lt_next u x).trans_le (next_le_marker hlt))
    · exact C_collapse hlt hC he


#print axioms indexValue_strict
#print axioms psi_mem_iff
end ClassicalBuchholz.Generalized
