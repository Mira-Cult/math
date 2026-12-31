import OrdinalAnalysisAdaptersBuchholzMathlib436.FullStrict
set_option autoImplicit false
namespace ClassicalBuchholz.Full
open Ordinal Order Cardinal Set
open scoped Ordinal Cardinal
-- Transport the standard order of WithTop Nat to the actual full alphabet.

theorem next_le_marker {u v : WithTop Nat} (h : u < v) : nextMarker u≤markerFull v := by
  cases u with
  | top => cases v <;> simp at h
  | coe u =>
    change nextMarker (some u)≤markerFull v
    rw [next_some]
    cases v with
    | top => exact (finite_lt_omegaMarker _).le
    | coe v => exact marker_mono (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp h))

theorem marker_mono_full {u v : WithTop Nat} (h : u≤v) : markerFull u≤markerFull v := by
  cases u with
  | top =>
    cases v with
    | top => rfl
    | coe v => exact False.elim (WithTop.not_top_le_coe v h)
  | coe u =>
    cases v with
    | top => exact (finite_lt_omegaMarker _).le
    | coe v => exact marker_mono (WithTop.coe_le_coe.mp h)

theorem psi_principal (v : WithTop Nat) (a : Ord) : Principal (psi v a) := by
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
theorem C_components {v : WithTop Nat} {a : Ord} {l : List Ord} (hl : NormalWord l)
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

theorem principal_provenance {v : WithTop Nat} {a y : Ord}
    (hy : Principal y) (hb : markerFull v≤y) (hc : y∈C a v) :
    ∃ u : WithTop Nat, ∃ x<a, x∈C a v ∧ x∈C x u ∧ y=psi u x := by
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

theorem psi_injective_eligible {u v : WithTop Nat} {a b : Ord} 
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

theorem psi_mem_iff {u v : WithTop Nat} {a x : Ord} 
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


#print axioms psi_mem_iff
end ClassicalBuchholz.Full
