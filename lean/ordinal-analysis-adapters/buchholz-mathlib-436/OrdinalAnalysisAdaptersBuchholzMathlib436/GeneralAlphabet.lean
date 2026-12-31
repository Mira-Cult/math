import OrdinalAnalysisAdaptersBuchholzMathlib436.FullAlphabet
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ClassicalBuchholz.Generalized
open Ordinal Order Cardinal Set
open scoped Ordinal Cardinal
variable {κ : Ord}
abbrev Index (κ : Ord) := WithTop κ.ToType
variable [Countable (Index κ)]
noncomputable def indexValue : (Index κ) → Ord
  | none => κ
  | some x => x.toOrd


noncomputable def markerFull (v : (Index κ)) : Ord :=
  if indexValue v=0 then 1 else ω_ (indexValue v)

noncomputable def nextMarker (v : (Index κ)) : Ord := ω_ (indexValue v+1)
noncomputable def cap (v : (Index κ)) : Cardinal.{1} := Cardinal.lift.{1} (ℵ_ (indexValue v))

theorem markerFull_pos (v : (Index κ)) : 0<markerFull v := by
  unfold markerFull
  split
  · exact zero_lt_one
  · exact omega_pos _

theorem cap_infinite (v : (Index κ)) : ℵ₀≤cap v := by
  unfold cap
  simp

theorem base_card (v : (Index κ)) : #(Set.Iio (markerFull v))≤cap v := by
  unfold markerFull cap
  split
  · rename_i he
    rw [he,Ordinal.cardinalMk_Iio]
    simp
  · rw [Ordinal.cardinalMk_Iio,card_omega]

theorem next_card (v : (Index κ)) : cap v < #(Set.Iio (nextMarker v)) := by
  rw [Ordinal.cardinalMk_Iio]
  unfold cap nextMarker
  rw [card_omega]
  apply Cardinal.lift_lt.mpr
  exact aleph_lt_aleph.mpr (lt_add_one _)

noncomputable def outputs (a : Ord)
    (prev : ∀ b<a, (Index κ)→Set Ord) (S : Set Ord) : Set Ord :=
  {y | ∃ (x : S) (u : (Index κ)) (h : x.val<a), x.val∈prev x.val h u ∧
    y=leastMissing (prev x.val h u)}

noncomputable def stage (a : Ord) (prev : ∀ b<a, (Index κ)→Set Ord)
    (v : (Index κ)) : Nat→Set Ord
  | 0 => Set.Iio (markerFull v)
  | n+1 => let S := stage a prev v n
    S ∪ wordOutputs S ∪ outputs a prev S

noncomputable def closure (a : Ord) (prev : ∀ b<a, (Index κ)→Set Ord) (v : (Index κ)) : Set Ord :=
  ⋃ n, stage a prev v n

noncomputable def C (a : Ord) : (Index κ)→Set Ord :=
  wellFounded_lt.fix (fun a prev=>closure a prev) a

noncomputable def psi (v : (Index κ)) (a : Ord) : Ord := leastMissing (C a v)

theorem C_eq (a : Ord) (v : (Index κ)) : C a v=closure a (fun b _=>C b) v := by
  unfold C
  rw [WellFounded.fix_eq]

theorem mem_C_iff {a : Ord} {v : (Index κ)} {x : Ord} :
    x∈C a v ↔ ∃ n, x∈stage a (fun b _=>C b) v n := by
  rw [C_eq,closure,Set.mem_iUnion]

theorem stage_step (a : Ord) (prev : ∀ b<a, (Index κ)→Set Ord) (v : (Index κ)) (n : Nat) :
    stage a prev v n ⊆ stage a prev v (n+1) :=
  fun _ h=>Or.inl (Or.inl h)

theorem stage_mono {a : Ord} {prev : ∀ b<a, (Index κ)→Set Ord}
    {v : (Index κ)} {n m : Nat} (h : n≤m) : stage a prev v n ⊆ stage a prev v m := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (stage_step _ _ _ _)

theorem C_base {a x : Ord} {v : (Index κ)} (hx : x<markerFull v) : x∈C a v :=
  mem_C_iff.mpr ⟨0,hx⟩

theorem stage_zero (a : Ord) (prev : ∀ b<a, (Index κ)→Set Ord) (v : (Index κ)) (n : Nat) :
    0∈stage a prev v n :=
  stage_mono (Nat.zero_le n) (markerFull_pos v)

theorem index_card : #(Index κ)≤(ℵ₀ : Cardinal.{0}) := Cardinal.mk_le_aleph0

theorem outputs_card (a : Ord) (prev : ∀ b<a, (Index κ)→Set Ord)
    (S : Set Ord) (k : Cardinal.{1}) (hk : ℵ₀≤k) (hc : #S≤k) :
    #(outputs a prev S)≤k := by
  let f : S × (Index κ)→Ord := fun x =>
    if h : x.1.val<a then leastMissing (prev x.1.val h x.2) else 0
  have hsub : outputs a prev S ⊆ Set.range f := by
    rintro y ⟨x,u,h,_,rfl⟩
    exact ⟨(x,u),by simp [f,h]⟩
  apply (mk_le_mk_of_subset hsub).trans
  apply mk_range_le.trans
  rw [mk_prod]
  simp only [Cardinal.lift_uzero]
  exact (mul_le_mul' hc ((Cardinal.lift_le.mpr index_card).trans (by simpa using hk))).trans_eq
    (mul_eq_self hk)

theorem stage_card (a : Ord) (prev : ∀ b<a, (Index κ)→Set Ord) (v : (Index κ)) (n : Nat) :
    #(stage a prev v n)≤cap v := by
  induction n with
  | zero => exact base_card v
  | succ n ih =>
    let S := stage a prev v n
    let k := cap v
    have ki : ℵ₀≤k := cap_infinite v
    have hword := wordOutputs_card S ⟨0,stage_zero a prev v n⟩ k ki ih
    have hcollapse := outputs_card a prev S k ki ih
    have h1 : #(S ∪ wordOutputs S : Set Ord)≤k :=
      (mk_union_le _ _).trans ((add_le_add ih hword).trans_eq (add_eq_self ki))
    exact (mk_union_le _ _).trans ((add_le_add h1 hcollapse).trans_eq (add_eq_self ki))

theorem C_card (a : Ord) (v : (Index κ)) : #(C a v)≤cap v := by
  rw [C_eq,closure]
  have h := mk_iUnion_le_lift (stage a (fun b _=>C b) v)
  simp only [Cardinal.lift_uzero,mk_nat,lift_aleph0] at h
  apply h.trans
  exact (mul_le_mul' (cap_infinite v) (ciSup_le (stage_card a _ v))).trans_eq
    (mul_eq_self (cap_infinite v))

theorem missing_below (a : Ord) (v : (Index κ)) : ∃ x<nextMarker v, x∉C a v := by
  by_contra! h
  have hh : #(Set.Iio (nextMarker v))≤ #(C a v) := mk_le_mk_of_subset h
  exact (next_card v).not_ge (hh.trans (C_card a v))

theorem psi_missing (v : (Index κ)) (a : Ord) : psi v a∉C a v := by
  obtain ⟨x,_,h⟩ := missing_below a v
  exact csInf_mem (s := (C a v)ᶜ) ⟨x,h⟩

theorem below_psi_mem {v : (Index κ)} {a x : Ord} (h : x<psi v a) : x∈C a v := by
  by_contra hx
  exact h.not_ge (csInf_le' (s := (C a v)ᶜ) hx)

theorem psi_lt_next (v : (Index κ)) (a : Ord) : psi v a<nextMarker v := by
  obtain ⟨x,hx,hmissing⟩ := missing_below a v
  exact (csInf_le' (s := (C a v)ᶜ) hmissing).trans_lt hx

theorem marker_le_psi (v : (Index κ)) (a : Ord) : markerFull v≤psi v a := by
  by_contra! h
  exact psi_missing v a (C_base h)

theorem C_collapse {a x : Ord} {u v : (Index κ)} (hx : x<a) (hC : x∈C a v)
    (eligible : x∈C x u) : psi u x∈C a v := by
  obtain ⟨n,hn⟩ := mem_C_iff.mp hC
  exact mem_C_iff.mpr ⟨n+1,Or.inr ⟨⟨x,hn⟩,u,hx,eligible,rfl⟩⟩

theorem C_word {a : Ord} {v : (Index κ)} {l : List Ord} (hl : NormalWord l)
    (hC : ∀ p∈l, p∈C a v) : wordValue l∈C a v := by
  have hstage : ∃ n, ∀ p∈l, p∈stage a (fun b _=>C b) v n := by
    clear hl
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons p l ih =>
      obtain ⟨m,hm⟩ := mem_C_iff.mp (hC p (by simp))
      obtain ⟨n,hn⟩ := ih (fun q hq=>hC q (by simp [hq]))
      refine ⟨max m n,?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact stage_mono (Nat.le_max_left _ _) hm
      · exact stage_mono (Nat.le_max_right _ _) (hn q hq)
  obtain ⟨n,hn⟩ := hstage
  let l' : List (stage a (fun b _=>C b) v n) := l.attach.map fun p=>⟨p.val,hn p.val p.property⟩
  have e : l'.map Subtype.val=l := by simp [l']
  exact mem_C_iff.mpr ⟨n+1,Or.inl (Or.inr ⟨l',e ▸ hl,by rw [e]⟩)⟩

theorem C_mono {a b : Ord} (hab : a≤b) (v : (Index κ)) : C a v ⊆ C b v := by
  intro y hy
  obtain ⟨n,hn⟩ := mem_C_iff.mp hy
  clear hy
  induction n generalizing y with
  | zero => exact C_base hn
  | succ n ih =>
    rcases hn with (hn|⟨l,hl,rfl⟩)|⟨x,u,hx,he,rfl⟩
    · exact ih hn
    · apply C_word hl
      intro p hp
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
      exact ih q.property
    · exact C_collapse (hx.trans_le hab) (ih x.property) he

theorem psi_mono {a b : Ord} (hab : a≤b) (v : (Index κ)) : psi v a≤psi v b :=
  csInf_le' (s := (C a v)ᶜ) (fun h=>psi_missing v b (C_mono hab v h))

#print axioms C_card
#print axioms psi_missing
#print axioms psi_mono
end ClassicalBuchholz.Generalized
