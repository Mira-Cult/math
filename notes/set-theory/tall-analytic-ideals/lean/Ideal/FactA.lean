module

public import Ideal.ResidualSelection
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Constructions
public import Mathlib.Data.List.OfFn

/-!
# The Baire property for projections with Baire-space witnesses

The base need not be second countable, metrizable or a Baire space.
We use the closed sets of points where a given projection is locally
nonmeagre. Off a meagre exception, membership in the closed set for a
prefix implies membership in one of the closed sets for its children.
-/

@[expose] public section
noncomputable section
namespace TallIdeal

open Filter Set Topology

variable {X : Type*} [TopologicalSpace X]

theorem exists_open_of_not_isMeagre {s : Set X}
    (hs : BaireMeasurableSet s) (hm : ¬ IsMeagre s) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∀ᶠ x in residual X, x ∈ U → x ∈ s := by
  obtain ⟨U, hU, he⟩ := hs.residualEq_isOpen
  have he' := eventuallyEqSet_iff.mp he
  refine ⟨U, hU, ?_, he'.mono fun _ hx => hx.mpr⟩
  by_contra h
  apply hm
  exact he'.mono fun x hx hxs => h ⟨x, hx.mp hxs⟩

namespace FactA

/-- Points where the set is nonmeagre on every open neighborhood. -/
def core (E : Set X) : Set X :=
  {x | ∀ U : Set X, IsOpen U → x ∈ U → ¬ IsMeagre (U ∩ E)}

lemma isClosed_core (E : Set X) : IsClosed (core E) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  change ¬ ∀ U : Set X, IsOpen U → x ∈ U → ¬ IsMeagre (U ∩ E) at hx
  push Not at hx
  obtain ⟨U, hU, hxU, hm⟩ := hx
  exact mem_of_superset (hU.mem_nhds hxU) (fun _ hy h => h _ hU hy hm)

lemma core_subset_closure {E S : Set X} (h : ∀ᶠ x in residual X, x ∈ E → x ∈ S) :
    core E ⊆ closure S := by
  intro x hx
  by_contra hxc
  exact hx _ isClosed_closure.isOpen_compl hxc
    (h.mono fun _ hy hmem => hmem.1 (subset_closure (hy hmem.2)))

lemma core_minimal {E S : Set X} (hS : BaireMeasurableSet S)
    (h : ∀ᶠ x in residual X, x ∈ E → x ∈ S) :
    ∀ᶠ x in residual X, x ∈ core E → x ∈ S := by
  obtain ⟨U, hU, hsu⟩ := hS.residualEq_isOpen
  have heu : ∀ᶠ x in residual X, x ∈ E → x ∈ U := by
    filter_upwards [h, eventuallyEqSet_iff.mp hsu] with x hx he
    exact fun hxE => he.mp (hx hxE)
  filter_upwards [eventuallyEqSet_iff.mp (closure_residualEq hU.isLocallyClosed),
    eventuallyEqSet_iff.mp hsu] with x hc he
  exact fun hx => he.mpr (hc.mp (core_subset_closure heu hx))

def pref (y : ℕ → ℕ) (k : ℕ) : List ℕ := List.ofFn (fun i : Fin k => y i)

lemma pref_succ (y : ℕ → ℕ) (k : ℕ) :
    pref y (k + 1) = (pref y k).concat (y k) := by
  unfold pref
  rw [List.ofFn_succ']
  rfl

def proj (C : Set (X × (ℕ → ℕ))) (t : List ℕ) : Set X :=
  {x | ∃ y, (x, y) ∈ C ∧ pref y t.length = t}

omit [TopologicalSpace X] in
lemma proj_subset_iUnion (C : Set (X × (ℕ → ℕ))) (t : List ℕ) :
    proj C t ⊆ ⋃ d : ℕ, proj C (t.concat d) := by
  rintro x ⟨y, hy, ht⟩
  refine mem_iUnion.mpr ⟨y t.length, y, hy, ?_⟩
  rw [List.length_concat, pref_succ, ht]

lemma mem_of_forall_closure {C : Set (X × (ℕ → ℕ))} (hC : IsClosed C)
    {x : X} {y : ℕ → ℕ} (h : ∀ k, x ∈ closure (proj C (pref y k))) : (x, y) ∈ C := by
  by_contra hxy
  have hmem : Cᶜ ∈ 𝓝 (x,y) := hC.isOpen_compl.mem_nhds hxy
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
  obtain ⟨U, hU, V, hV, huv⟩ := hmem
  have aux (k : ℕ) : ∃ b : ℕ → ℕ, b ∉ V ∧ pref b k = pref y k := by
    obtain ⟨a, hau, b, hab, hb⟩ := mem_closure_iff_nhds.mp (h k) U hU
    have hl : (pref y k).length = k := List.length_ofFn
    rw [hl] at hb
    exact ⟨b, fun hbv => huv (show (a,b) ∈ U ×ˢ V from ⟨hau,hbv⟩) hab, hb⟩
  choose b hneg hpre using aux
  have ht : Tendsto b atTop (𝓝 y) := by
    rw [tendsto_pi_nhds]
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with k hik
    exact (congrFun (List.ofFn_injective (hpre k)) ⟨i,hik⟩).symm
  obtain ⟨k, hk⟩ := (ht.eventually (show ∀ᶠ v in 𝓝 y, v ∈ V from hV)).exists
  exact hneg k hk

omit [TopologicalSpace X] in
lemma branch {F : List ℕ → Set X} {x : X} (hroot : x ∈ F [])
    (hnext : ∀ t, x ∈ F t → ∃ d, x ∈ F (t.concat d)) :
    ∃ y : ℕ → ℕ, ∀ k, x ∈ F (pref y k) := by
  classical
  have aux (t : List ℕ) : ∃ d, x ∈ F t → x ∈ F (t.concat d) := by
    by_cases ht : x ∈ F t
    · obtain ⟨d, hd⟩ := hnext t ht
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose digit hdigit using aux
  let path : ℕ → List ℕ := Nat.rec [] (fun _ t => t.concat (digit t))
  let y : ℕ → ℕ := fun k => digit (path k)
  have he (k : ℕ) : pref y k = path k := by
    induction k with
    | zero => simp [pref, path]
    | succ k ih =>
      rw [pref_succ, ih]
  refine ⟨y, fun k => ?_⟩
  rw [he]
  induction k with
  | zero => exact hroot
  | succ k ih => exact hdigit (path k) ih

lemma dense_open_sequence {s : Set X} (h : s ∈ residual X) :
    ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ (∀ n, Dense (U n)) ∧
      ∀ x, (∀ n, x ∈ U n) → x ∈ s := by
  obtain ⟨S, hop, hd, hc, hsub⟩ := mem_residual_iff.mp h
  obtain ⟨U, hU⟩ := (hc.insert univ).exists_eq_range (Set.insert_nonempty _ _)
  have hall (n) : U n ∈ insert (univ : Set X) S := by
    rw [hU]
    exact mem_range_self n
  refine ⟨U, ?_, ?_, ?_⟩
  · intro n
    rcases Set.mem_insert_iff.mp (hall n) with he | hs
    · rw [he]
      exact isOpen_univ
    · exact hop _ hs
  · intro n
    rcases Set.mem_insert_iff.mp (hall n) with he | hs
    · rw [he]
      exact dense_univ
    · exact hd _ hs
  · intro x hx
    apply hsub
    rw [mem_sInter]
    intro V hV
    have hv' : V ∈ insert (univ : Set X) S := Set.mem_insert_of_mem _ hV
    rw [hU] at hv'
    obtain ⟨n, rfl⟩ := hv'
    exact hx n

/-- A residual locally constant selector can splice arbitrarily many
open dense conditions into one residual condition. -/
lemma selected_dense {T : Type*} {f : X → T}
    (hf : ∀ᶠ x in residual X, ∀ᶠ y in 𝓝 x, f y = f x)
    (U : T → Set X) (ho : ∀ t, IsOpen (U t)) (hd : ∀ t, Dense (U t)) :
    ∀ᶠ x in residual X, x ∈ U (f x) := by
  let D := interior {x | x ∈ U (f x)}
  filter_upwards [hf, eventuallyEqSet_iff.mp (closure_residualEq
    (show IsOpen D from isOpen_interior).isLocallyClosed)] with x hx hcl
  apply interior_subset (hcl.mp ?_)
  rw [mem_closure_iff]
  intro W hw hxw
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.mp hx
  obtain ⟨y, ⟨hyw, hyv⟩, hyu⟩ := (hd (f x)).inter_open_nonempty
    (W ∩ V) (hw.inter hVo) ⟨x, hxw, hxV⟩
  refine ⟨y, hyw, mem_interior.mpr ⟨V ∩ U (f x), ?_, hVo.inter (ho _), hyv, hyu⟩⟩
  intro z hz
  change z ∈ U (f z)
  rw [hV z hz.1]
  exact hz.2

/-- The part of a set outside its core is locally meagre, hence meagre. -/
lemma cover (E : Set X) : ∀ᶠ x in residual X, x ∈ E → x ∈ core E := by
  let B := E \ core E
  let T := {u : Set X // IsOpen u ∧ IsMeagre (u ∩ B)}
  have : Nonempty T := ⟨⟨∅, isOpen_empty, by rw [empty_inter]; exact IsMeagre.empty⟩⟩
  let U : T → Set X := fun t => t.val
  have hd : Dense (⋃ t, U t) := by
    rw [dense_iff_inter_open]
    intro W hw hne
    by_cases h : (W ∩ B).Nonempty
    · obtain ⟨x, hxW, _, hxcore⟩ := h
      change ¬ ∀ V : Set X, IsOpen V → x ∈ V → ¬ IsMeagre (V ∩ E) at hxcore
      push Not at hxcore
      obtain ⟨V, hV, hxV, hm⟩ := hxcore
      let t : T := ⟨V, hV, IsMeagre.mono (s := V ∩ E) (t := V ∩ B) (fun _ hy => ⟨hy.1, hy.2.1⟩) hm⟩
      exact ⟨x, hxW, mem_iUnion.mpr ⟨t, hxV⟩⟩
    · have hm : IsMeagre (W ∩ B) := by
        rw [Set.not_nonempty_iff_eq_empty.mp h]
        exact IsMeagre.empty
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, hx, mem_iUnion.mpr ⟨⟨W, hw, hm⟩, hx⟩⟩
  obtain ⟨f, hf⟩ := exists_residual_locallyConstant U (fun t => t.2.1) hd
  choose G hop hden hsub using fun t : T =>
    dense_open_sequence (s := (U t ∩ B)ᶜ) t.2.2
  have hall : ∀ᶠ x in residual X, ∀ n, x ∈ G (f x) n :=
    eventually_countable_forall.mpr fun n =>
      selected_dense (hf.mono fun _ hx => hx.2) (fun t => G t n)
        (fun t => hop t n) (fun t => hden t n)
  filter_upwards [hf, hall] with x hx hg
  intro hxE
  by_contra hxcore
  exact hsub (f x) x hg ⟨hx.1, hxE, hxcore⟩

end FactA

open FactA in
/-- Closed projections with Baire-space witnesses have the Baire property
in an arbitrary topological space. -/
theorem baireMeasurableSet_projection {C : Set (X × (ℕ → ℕ))} (hC : IsClosed C) :
    BaireMeasurableSet {x | ∃ y, (x, y) ∈ C} := by
  let F (t : List ℕ) := core (proj C t)
  have hF (t) : BaireMeasurableSet (F t) := by
    exact ((isClosed_core (proj C t)).isOpen_compl.baireMeasurableSet).of_compl
  have hn (t) : ∀ᶠ x in residual X, x ∈ F t → ∃ d, x ∈ F (t.concat d) := by
    have hu : ∀ᶠ x in residual X, x ∈ proj C t → x ∈ ⋃ d : ℕ, F (t.concat d) := by
      filter_upwards [eventually_countable_forall.mpr
        (fun d : ℕ => cover (proj C (t.concat d)))] with x hx
      intro ht
      obtain ⟨d,hd⟩ := mem_iUnion.mp (proj_subset_iUnion C t ht)
      exact mem_iUnion.mpr ⟨d,hx d hd⟩
    have hi := core_minimal (BaireMeasurableSet.iUnion
      (fun d : ℕ => hF (t.concat d))) hu
    exact hi.mono fun _ hx hf => mem_iUnion.mp (hx hf)
  apply (hF []).congr
  rw [eventuallyEqSet_iff]
  filter_upwards [cover (proj C []), eventually_countable_forall.mpr hn] with x hx hn'
  constructor
  · intro hroot
    obtain ⟨y, hy⟩ := branch (F := F) hroot hn'
    exact ⟨y, mem_of_forall_closure hC fun k =>
      core_subset_closure (.of_forall fun _ he => he) (hy k)⟩
  · rintro ⟨y, hy⟩
    exact hx ⟨y, hy, by simp [pref]⟩

end TallIdeal
