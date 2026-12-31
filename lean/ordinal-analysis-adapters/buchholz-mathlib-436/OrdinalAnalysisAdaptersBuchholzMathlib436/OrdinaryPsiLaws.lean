import OrdinalAnalysisAdaptersBuchholzMathlib436.OrdinaryPsi

/-! Principal provenance, generator eligibility and exact low interval
laws of the independent ordinal collapse (Buchholz 1986, Lemmas 1.2–1.5). -/
set_option autoImplicit false
namespace ClassicalBuchholz
open Ordinal Order Set
open scoped Ordinal

theorem mem_C_iff {m v : Nat} {a x : Ord} :
    x∈C m a v ↔ ∃ n, x∈stage m a (fun b _ => C m b) v n := by
  rw [C_eq,closure,Set.mem_iUnion]

theorem liftList {S : Set Ord} (l : List Ord) (h : ∀ x∈l, x∈S) :
    ∃ r : List S, r.map Subtype.val=l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons x l ih =>
    obtain ⟨r,hr⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨⟨x,h x (by simp)⟩::r,by simp [hr]⟩

theorem finite_stage {m v : Nat} {a : Ord} (l : List Ord)
    (h : ∀ x∈l, x∈C m a v) :
    ∃ n, ∀ x∈l, x∈stage m a (fun b _ => C m b) v n := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x l ih =>
    obtain ⟨n,hn⟩ := mem_C_iff.mp (h x (by simp))
    obtain ⟨k,hk⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨max n k,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact stage_mono (Nat.le_max_left _ _) hn
    · exact stage_mono (Nat.le_max_right _ _) (hk _ hy)

theorem C_word {m v : Nat} {a : Ord} {l : List Ord} (hn : NormalWord l)
    (h : ∀ x∈l, x∈C m a v) : wordValue l∈C m a v := by
  obtain ⟨n,hn'⟩ := finite_stage l h
  obtain ⟨r,hr⟩ := liftList l hn'
  refine mem_C_iff.mpr ⟨n+1,Or.inl (Or.inr ?_)⟩
  exact ⟨r,hr ▸ hn,by rw [hr]⟩

theorem C_collapse {m u v : Nat} {a x : Ord} (hu : u≤m)
    (hx : x<a) (hxC : x∈C m a v) (he : x∈C m x u) :
    psi m u x∈C m a v := by
  obtain ⟨n,hn⟩ := mem_C_iff.mp hxC
  refine mem_C_iff.mpr ⟨n+1,Or.inr ?_⟩
  exact ⟨⟨x,hn⟩,u,hx,hu,he,rfl⟩

theorem stage_alpha_mono {m v : Nat} {a b : Ord} (h : a≤b) (n : Nat) :
    stage m a (fun x _ => C m x) v n ⊆ stage m b (fun x _ => C m x) v n := by
  induction n with
  | zero => exact Set.Subset.rfl
  | succ n ih =>
    intro x hx
    rcases hx with (hx|⟨l,hl,rfl⟩)|⟨y,u,hy,hu,hyC,rfl⟩
    · exact Or.inl (Or.inl (ih hx))
    · let l' := l.map (fun p => (⟨p.val,ih p.property⟩ :
          {x // x∈stage m b (fun x _ => C m x) v n}))
      have he : l'.map Subtype.val=l.map Subtype.val := by
        simp [l',List.map_map]
      exact Or.inl (Or.inr ⟨l',he ▸ hl,by rw [he]⟩)
    · exact Or.inr ⟨⟨y.val,ih y.property⟩,u,hy.trans_le h,hu,hyC,rfl⟩

theorem C_mono {m v : Nat} {a b : Ord} (h : a≤b) : C m a v ⊆ C m b v := by
  intro x hx
  obtain ⟨n,hn⟩ := mem_C_iff.mp hx
  exact mem_C_iff.mpr ⟨n,stage_alpha_mono h n hn⟩

theorem psi_mono {m v : Nat} {a b : Ord} (h : a≤b) : psi m v a≤psi m v b := by
  by_contra! hlt
  exact psi_missing m v b (C_mono h (below_psi_mem hlt))

theorem psi_strict {m v : Nat} {a b : Ord} (hv : v≤m) (h : a<b) (ha : a∈C m a v) :
    psi m v a<psi m v b := by
  apply lt_of_le_of_ne (psi_mono h.le)
  intro he
  have hmem : psi m v a∈C m b v := C_collapse hv h (C_mono h.le ha) ha
  rw [he] at hmem
  exact psi_missing m v b hmem

theorem psi_principal (m v : Nat) (a : Ord) : Principal (psi m v a) := by
  have hpos : 0<psi m v a := (marker_pos v).trans_le (marker_le_psi m v a)
  obtain ⟨l,hl,he⟩ := word_exists (psi m v a)
  by_cases h : ∃ p : Ord, l=[p]
  · obtain ⟨p,rfl⟩ := h
    have hep : p=psi m v a := by simpa using he
    rw [←hep]
    exact normal_head hl
  · exfalso
    apply psi_missing m v a
    rw [←he]
    apply C_word hl
    intro p hp
    exact below_psi_mem (he ▸ word_component_lt hl (fun p h' => h ⟨p,h'⟩) hp)

/-- Every word in C has all its canonical principal components in C. -/
theorem C_components {m v : Nat} {a : Ord} {l : List Ord} (hl : NormalWord l)
    (h : wordValue l∈C m a v) : ∀ p∈l, p∈C m a v := by
  obtain ⟨n,hn⟩ := mem_C_iff.mp h
  clear h
  induction n generalizing l with
  | zero =>
    intro p hp
    exact C_base ((component_le_value hp).trans_lt hn)
  | succ n ih =>
    rcases hn with (hn|⟨r,hr,he⟩)|⟨x,u,hx,hu,he,heq⟩
    · exact ih hl hn
    · have eq := word_unique hl hr he.symm
      rw [eq]
      intro p hp
      obtain ⟨q,hq,heq⟩ := List.mem_map.mp hp
      rw [←heq]
      exact mem_C_iff.mpr ⟨n,q.property⟩
    · have hl' := principal_word_unique (psi_principal m u x.val) hl heq
      rw [hl']
      intro p hp
      have ep : p=psi m u x.val := by simpa using hp
      rw [ep]
      exact C_collapse hu hx (mem_C_iff.mpr ⟨n,x.property⟩) he

theorem principal_provenance {m v : Nat} {a y : Ord}
    (hy : Principal y) (hb : marker v≤y) (hc : y∈C m a v) :
    ∃ u≤m, ∃ x<a, x∈C m a v ∧ x∈C m x u ∧ y=psi m u x := by
  obtain ⟨n,hn⟩ := mem_C_iff.mp hc
  induction n with
  | zero => exact False.elim (hb.not_gt hn)
  | succ n ih =>
    rcases hn with (hn|⟨l,hl,he⟩)|⟨x,u,hx,hu,hxx,he⟩
    · exact ih hn
    · have hsingle := principal_word_unique hy hl he
      have hm : y∈l.map Subtype.val := by rw [hsingle]; simp
      obtain ⟨p,_,hpy⟩ := List.mem_map.mp hm
      exact ih (hpy ▸ p.property)
    · exact ⟨u,hu,x.val,hx,mem_C_iff.mpr ⟨n,x.property⟩,hxx,he⟩

theorem psi_injective_eligible {m u v : Nat} {a b : Ord} (hu : u≤m) (hv : v≤m)
    (ha : a∈C m a u) (hb : b∈C m b v) (h : psi m u a=psi m v b) :
    u=v ∧ a=b := by
  have he : u=v := by
    rcases Nat.lt_trichotomy u v with ht|eq|ht
    · have hlt := (psi_lt_marker m u a).trans_le
          ((marker_mono (show u+1≤v by omega)).trans (marker_le_psi m v b))
      exact False.elim (hlt.ne h)
    · exact eq
    · have hlt := (psi_lt_marker m v b).trans_le
          ((marker_mono (show v+1≤u by omega)).trans (marker_le_psi m u a))
      exact False.elim (hlt.ne h.symm)
  subst v
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy a b with ht|eq|ht
  · exact False.elim ((psi_strict hu ht ha).ne h)
  · exact eq
  · exact False.elim ((psi_strict hu ht hb).ne h.symm)

theorem psi_mem_iff {m u v : Nat} {a x : Ord} (hu : u≤m)
    (he : x∈C m x u) : psi m u x∈C m a v ↔ u<v ∨ (x<a ∧ x∈C m a v) := by
  constructor
  · intro hc
    by_cases hlt : u<v
    · exact Or.inl hlt
    · have hb : marker v≤psi m u x := (marker_mono (Nat.le_of_not_gt hlt)).trans (marker_le_psi m u x)
      obtain ⟨w,hw,y,hy,hyC,hyE,heq⟩ := principal_provenance (psi_principal m u x) hb hc
      obtain ⟨rfl,rfl⟩ := psi_injective_eligible hu hw he hyE heq
      exact Or.inr ⟨hy,hyC⟩
  · rintro (hlt|⟨hlt,hC⟩)
    · exact C_base ((psi_lt_marker m u x).trans_le (marker_mono (show u+1≤v by omega)))
    · exact C_collapse hu hlt hC he

theorem low_interval {m v : Nat} {a y : Ord} (hy : y<marker (v+1)) :
    y∈C m a v ↔ y<psi m v a := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := mem_C_iff.mp h
    clear h
    induction n generalizing y with
    | zero => exact hn.trans_le (marker_le_psi m v a)
    | succ n ih =>
      rcases hn with (hn|⟨l,hl,rfl⟩)|⟨x,u,hx,hu,he,rfl⟩
      · exact ih hy hn
      · apply word_lt_principal (psi_principal m v a)
        intro p hp
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        exact ih ((component_le_value hp).trans_lt hy) q.property
      · rcases Nat.lt_trichotomy u v with hlt|eq|hgt
        · exact (psi_lt_marker m u x.val).trans_le
            ((marker_mono (show u+1≤v by omega)).trans (marker_le_psi m v a))
        · subst u
          exact psi_strict hu hx he
        · exact False.elim (hy.not_ge ((marker_mono (show v+1≤u by omega)).trans (marker_le_psi m u x.val)))
  · exact below_psi_mem

#print axioms psi_strict
#print axioms psi_principal
#print axioms psi_mem_iff
#print axioms low_interval
end ClassicalBuchholz
