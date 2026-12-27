namespace LaverTools.FiniteLD.Doubling

/-- Inclusive finite right-application reachability with all new factors
    nonidentity. -/
inductive RightReach : GoodRow → GoodRow → Prop where
  | refl (a) : RightReach a a
  | step {a x b : GoodRow} (hx : x≠GoodRow.one)
      (rest : RightReach (a.app x) b) : RightReach a b

theorem RightReach.nonidentity {a b : GoodRow} (h : RightReach a b) (ha : a≠GoodRow.one) :
    b≠GoodRow.one := by
  induction h with
  | refl => exact ha
  | @step a x b hx rest ih =>
    exact ih (canonicalGoodAlgebra.critical_app a x hx).1

theorem RightReach.snoc {a b x : GoodRow} (h : RightReach a b) (hx : x≠GoodRow.one) :
    RightReach a (b.app x) := by
  induction h with
  | refl => exact RightReach.step hx (RightReach.refl _)
  | step hy rest ih => exact RightReach.step hy ih

theorem RightReach.map_left {a b : GoodRow} (h : RightReach a b) (L : GoodRow) :
    RightReach (L.app a) (L.app b) := by
  induction h with
  | refl => exact RightReach.refl _
  | @step a x b hx rest ih =>
    have hld := canonicalGoodAlgebra.ld L a x
    change L.app (a.app x)=(L.app a).app (L.app x) at hld
    rw [hld] at ih
    exact RightReach.step (canonicalGoodAlgebra.critical_app L x hx).1 ih

theorem RightReach.to_prefixes {a b : GoodRow} (h : RightReach a b) :
    ∃ xs : List GoodRow, (∀ x ∈ xs, x≠GoodRow.one) ∧
      b ∈ canonicalGoodAlgebra.prefixes a xs := by
  induction h with
  | refl a => exact ⟨[],by simp,by simp [LaverGap.GoodAlgebra.prefixes]⟩
  | @step a x b hx rest ih =>
    obtain ⟨xs,hxs,hb⟩ := ih
    refine ⟨x::xs,?_,?_⟩
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hx
      · exact hxs y hy
    · simp only [LaverGap.GoodAlgebra.prefixes,List.mem_cons]
      exact Or.inr hb

/-- At high enough finite cuts the rank of a nonidentity element is below top. -/
theorem GoodRow.non_top_at {a : GoodRow} (ha : a≠GoodRow.one)
    {e : Nat} (he : a.cr<e) : (a.val.a e).val<canonicalRank e := by
  by_cases h : (a.val.a e).val<canonicalRank e
  · exact h
  · have hat : a.val.a e=top (canonicalRank e) := Fin.ext (by have := (a.val.a e).isLt; simp [top]; omega)
    have hz := (a.val.value_zero e).mpr hat
    have hle := (a.val.crit_rank (a.nonidentity ha) e).mp hz
    change e≤a.cr at hle
    omega

theorem RightReach.rank_mono {a b : GoodRow} (h : RightReach a b) (ha : a≠GoodRow.one) :
    ∃ N, ∀ e, N≤e → (a.val.a e).val≤(b.val.a e).val := by
  induction h with
  | refl a => exact ⟨0,fun _ _ => Nat.le_refl _⟩
  | @step a x b hx rest ih =>
    obtain ⟨N,hN⟩ := ih (canonicalGoodAlgebra.critical_app a x hx).1
    refine ⟨max N (a.cr+1),?_⟩
    intro e he
    have hlt : a.cr<e := by omega
    have hg := growth (canonical_laws e) (a.val.a e) (x.val.a e) (GoodRow.non_top_at ha hlt)
    have h2 := hN e (by omega)
    change (a.val.a e).val<((a.app x).val.a e).val at hg
    exact Nat.le_trans (Nat.le_of_lt hg) h2

theorem RightReach.strict_after_step {a x b : GoodRow} (h : RightReach (a.app x) b)
    (ha : a≠GoodRow.one) (hx : x≠GoodRow.one) : a≠b := by
  obtain ⟨N,hN⟩ := h.rank_mono (canonicalGoodAlgebra.critical_app a x hx).1
  let e := max N (a.cr+1)
  have hg := growth (canonical_laws e) (a.val.a e) (x.val.a e)
    (GoodRow.non_top_at ha (by dsimp [e]; omega))
  have h2 := hN e (by dsimp [e]; omega)
  change (a.val.a e).val<((a.app x).val.a e).val at hg
  intro he
  rw [← he] at h2
  omega

inductive ColoredTree (ι : Type) where
  | leaf : ι → ColoredTree ι
  | node : ColoredTree ι → ColoredTree ι → ColoredTree ι

inductive TreeShape where
  | leaf : TreeShape
  | node : TreeShape → TreeShape → TreeShape

def ColoredTree.shape {ι : Type} : ColoredTree ι → TreeShape
  | .leaf _ => .leaf
  | .node a b => .node a.shape b.shape

def ColoredTree.eval {ι : Type} (G : ι → GoodRow) : ColoredTree ι → GoodRow
  | .leaf i => G i
  | .node a b => (a.eval G).app (b.eval G)

theorem ColoredTree.eval_nonidentity {ι : Type} (G : ι → GoodRow)
    (hG : ∀ i, G i≠GoodRow.one) (t : ColoredTree ι) : t.eval G≠GoodRow.one := by
  induction t with
  | leaf i => exact hG i
  | node a b _ hb => exact (canonicalGoodAlgebra.critical_app (a.eval G) (b.eval G) hb).1

/-- If equal-shape colored trees differ, descend to the first left-to-right
    mismatch. At right turns the common left sibling acts on both paths;
    at left turns the outside right sibling extends each path. -/
theorem ColoredTree.mismatch_reach {ι : Type} (G : ι → GoodRow)
    (hG : ∀ i, G i≠GoodRow.one) (u v : ColoredTree ι)
    (hs : u.shape=v.shape) (hm : u≠v) :
    ∃ i j, i≠j ∧ ∃ a : GoodRow,
      RightReach (a.app (G i)) (u.eval G) ∧ RightReach (a.app (G j)) (v.eval G) := by
  induction u generalizing v with
  | leaf i =>
    cases v with
    | leaf j =>
      have hij : i≠j := fun he => hm (congrArg ColoredTree.leaf he)
      refine ⟨i,j,hij,GoodRow.one,?_,?_⟩
      · change RightReach (GoodRow.one.app (G i)) (G i)
        rw [show GoodRow.one.app (G i)=G i from canonicalGoodAlgebra.one_app _]
        exact RightReach.refl _
      · change RightReach (GoodRow.one.app (G j)) (G j)
        rw [show GoodRow.one.app (G j)=G j from canonicalGoodAlgebra.one_app _]
        exact RightReach.refl _
    | node v1 v2 => cases hs
  | node u1 u2 ih1 ih2 =>
    cases v with
    | leaf j => cases hs
    | node v1 v2 =>
      have hs1 : u1.shape=v1.shape := by injection hs
      have hs2 : u2.shape=v2.shape := by injection hs
      classical
      by_cases he : u1=v1
      · subst v1
        have hm2 : u2≠v2 := fun h => hm (congrArg (ColoredTree.node u1) h)
        obtain ⟨i,j,hij,a,hu,hv⟩ := ih2 v2 hs2 hm2
        let L := u1.eval G
        have h1 := hu.map_left L
        have h2 := hv.map_left L
        have e1 := canonicalGoodAlgebra.comp_app L a (G i)
        have e2 := canonicalGoodAlgebra.comp_app L a (G j)
        change (L.comp a).app (G i)=L.app (a.app (G i)) at e1
        change (L.comp a).app (G j)=L.app (a.app (G j)) at e2
        rw [← e1] at h1
        rw [← e2] at h2
        exact ⟨i,j,hij,L.comp a,h1,h2⟩
      · obtain ⟨i,j,hij,a,hu,hv⟩ := ih1 v1 hs1 he
        exact ⟨i,j,hij,a,hu.snoc (u2.eval_nonidentity G hG),hv.snoc (v2.eval_nonidentity G hG)⟩

inductive ColoredTree.LeftPrefix {ι : Type} : ColoredTree ι → ColoredTree ι → Prop where
  | refl u : LeftPrefix u u
  | extend {u v w} : LeftPrefix u v → LeftPrefix u (.node v w)

theorem ColoredTree.LeftPrefix.reach {ι : Type} {G : ι → GoodRow}
    (hG : ∀ i, G i≠GoodRow.one) {u v : ColoredTree ι} (h : LeftPrefix u v) :
    RightReach (u.eval G) (v.eval G) := by
  induction h with
  | refl => exact RightReach.refl _
  | @extend v w _ ih => exact ih.snoc (w.eval_nonidentity G hG)

theorem ColoredTree.LeftPrefix.rank_mono {ι : Type} {G : ι → GoodRow}
    (hG : ∀ i, G i≠GoodRow.one) {u v : ColoredTree ι} (h : LeftPrefix u v) :
    ∃ N, ∀ e, N≤e → ((u.eval G).val.a e).val≤((v.eval G).val.a e).val :=
  (h.reach hG).rank_mono (u.eval_nonidentity G hG)

theorem ColoredTree.LeftPrefix.strict_non_equal {ι : Type} {G : ι → GoodRow}
    (hG : ∀ i, G i≠GoodRow.one) {u v : ColoredTree ι} (h : LeftPrefix u v) (hne : u≠v) :
    u.eval G≠v.eval G := by
  cases h with
  | refl => exact False.elim (hne rfl)
  | @extend w z hp =>
    obtain ⟨N,hN⟩ := hp.rank_mono hG
    let e := max N ((w.eval G).cr+1)
    have hg := growth (canonical_laws e) ((w.eval G).val.a e) ((z.eval G).val.a e)
      (GoodRow.non_top_at (w.eval_nonidentity G hG) (by dsimp [e]; omega))
    have hl := hN e (by dsimp [e]; omega)
    change ((w.eval G).val.a e).val<(((ColoredTree.node w z).eval G).val.a e).val at hg
    intro he
    rw [← he] at hg
    omega

/-- Actual separation property of a family of colored generators. -/
def SeparatedFamily {ι : Type} (G : ι→GoodRow) : Prop :=
  ∀ i j, i≠j → ∀ (a u v : GoodRow),
    RightReach (a.app (G i)) u → RightReach (a.app (G j)) v → u≠v

theorem ColoredTree.same_shape_distinct {ι : Type} {G : ι→GoodRow}
    (hG : ∀ i, G i≠GoodRow.one) (hsep : SeparatedFamily G)
    {u v : ColoredTree ι} (hs : u.shape=v.shape) (hm : u≠v) : u.eval G≠v.eval G := by
  obtain ⟨i,j,hij,a,hu,hv⟩ := u.mismatch_reach G hG v hs hm
  exact hsep i j hij a _ _ hu hv

/-- The actual path-disjointness theorem supplies the separated-family
    hypothesis whenever enumerations are pairwise almost disjoint. -/
noncomputable def enumeratedGenerators {ι : Type} (h : LT) (s : ι→Nat→Nat) (i : ι) : GoodRow :=
  blockGenerator h (indexEx (s i))

theorem enumeratedGenerators_separated {ι : Type} (h : LT) (s : ι→Nat→Nat)
    (hs : ∀ i j k, j<k → s i j<s i k)
    (hpos : ∀ i, ∃ j, 0<indexEx (s i) j)
    (hdis : ∀ i j, i≠j → ∃ N, ∀ k, N≤k →
      (∃ a, s i a=k) → (∃ b, s j b=k) → False) :
    SeparatedFamily (enumeratedGenerators h s) := by
  intro i j hij a u v hu hv
  obtain ⟨is,his⟩ := hpos i
  obtain ⟨it,hit⟩ := hpos j
  obtain ⟨N,hN⟩ := hdis i j hij
  obtain ⟨xs,hxs,hxu⟩ := hu.to_prefixes
  obtain ⟨ys,hys,hyv⟩ := hv.to_prefixes
  exact generator_path_separation h a (s i) (s j) (hs i) (hs j)
    is it his hit xs ys hxs hys N hN u v hxu hyv

#print axioms ColoredTree.mismatch_reach
#print axioms ColoredTree.LeftPrefix.strict_non_equal
#print axioms enumeratedGenerators_separated
end LaverTools.FiniteLD.Doubling
