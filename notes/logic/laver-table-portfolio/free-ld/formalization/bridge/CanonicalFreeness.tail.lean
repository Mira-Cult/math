namespace LaverTools.FiniteLD.Doubling

theorem RightReach.trans {a b c : GoodRow} (h : RightReach a b) (g : RightReach b c) :
    RightReach a c := by
  induction h with
  | refl => exact g
  | step hx rest ih => exact RightReach.step hx (ih g)

/-- Convert the independent colored expansion comparator's syntax to the
    evaluated tree syntax. The conversion has an explicit inverse. -/
def compareTreeToLocal {ι : Type} : C1ColoredComparison.ColoredTree ι → ColoredTree ι
  | .leaf i => .leaf i
  | .node u v => .node (compareTreeToLocal u) (compareTreeToLocal v)

def localTreeToCompare {ι : Type} : ColoredTree ι → C1ColoredComparison.ColoredTree ι
  | .leaf i => .leaf i
  | .node u v => .node (localTreeToCompare u) (localTreeToCompare v)

theorem compareTree_inverse {ι : Type} (u : C1ColoredComparison.ColoredTree ι) :
    localTreeToCompare (compareTreeToLocal u)=u := by
  induction u with
  | leaf => rfl
  | node u v hu hv => simp [compareTreeToLocal,localTreeToCompare,hu,hv]

theorem compareTree_inj {ι : Type} {u v : C1ColoredComparison.ColoredTree ι}
    (h : compareTreeToLocal u=compareTreeToLocal v) : u=v := by
  have h' := congrArg localTreeToCompare h
  rwa [compareTree_inverse,compareTree_inverse] at h'

def comparatorShapeToLocal : C1Interpolation.Term → TreeShape
  | .x => .leaf
  | .app u v => .node (comparatorShapeToLocal u) (comparatorShapeToLocal v)

theorem compareTree_shape {ι : Type} (u : C1ColoredComparison.ColoredTree ι) :
    (compareTreeToLocal u).shape=comparatorShapeToLocal u.shape := by
  induction u with
  | leaf => rfl
  | node u v hu hv =>
    simp [compareTreeToLocal,ColoredTree.shape,C1ColoredComparison.ColoredTree.shape,
      comparatorShapeToLocal,hu,hv]

theorem compareTree_eval {ι : Type} (G : ι→GoodRow) (u : C1ColoredComparison.ColoredTree ι) :
    (compareTreeToLocal u).eval G=u.eval GoodRow.app G := by
  induction u with
  | leaf => rfl
  | node u v hu hv =>
    simp [compareTreeToLocal,ColoredTree.eval,C1ColoredComparison.ColoredTree.eval,hu,hv]

theorem compareTree_prefix {ι : Type} {u v : C1ColoredComparison.ColoredTree ι}
    (h : C1ColoredComparison.ColoredTree.Prefix u v) :
    ColoredTree.LeftPrefix (compareTreeToLocal u) (compareTreeToLocal v) := by
  induction h with
  | one => exact ColoredTree.LeftPrefix.extend (ColoredTree.LeftPrefix.refl _)
  | tail c h ih => exact ColoredTree.LeftPrefix.extend ih

def comparatorTreeNodes {ι : Type} : C1ColoredComparison.ColoredTree ι → Nat
  | .leaf _ => 1
  | .node a b => comparatorTreeNodes a+comparatorTreeNodes b+1

theorem compareTree_prefix_proper {ι : Type} {u v : C1ColoredComparison.ColoredTree ι}
    (h : C1ColoredComparison.ColoredTree.Prefix u v) :
    comparatorTreeNodes u<comparatorTreeNodes v := by
  induction h with
  | one => simp [comparatorTreeNodes]; omega
  | tail c h ih => simp [comparatorTreeNodes]; omega

theorem compareTree_prefix_ne {ι : Type} {u v : C1ColoredComparison.ColoredTree ι}
    (h : C1ColoredComparison.ColoredTree.Prefix u v) :
    compareTreeToLocal u≠compareTreeToLocal v := by
  intro he
  have h' := compareTree_inj he
  have hh := compareTree_prefix_proper h
  rw [h'] at hh
  omega

/-- Proper comparable shapes cannot evaluate equally: if the matching
    colored prefix differs, extend one mismatch path; if it agrees, use
    the finite-rank strict-left-prefix theorem. -/
theorem compareTree_proper_shape_no_equal {ι : Type} {G : ι→GoodRow}
    (hG : ∀ i, G i≠GoodRow.one) (hsep : SeparatedFamily G)
    {u v c : C1ColoredComparison.ColoredTree ι}
    (hp : C1ColoredComparison.ColoredTree.Prefix c v)
    (hs : c.shape=u.shape) : u.eval GoodRow.app G≠v.eval GoodRow.app G := by
  let U := compareTreeToLocal u
  let V := compareTreeToLocal v
  let C := compareTreeToLocal c
  have hshape : U.shape=C.shape := by
    dsimp [U,C]
    rw [compareTree_shape,compareTree_shape,hs]
  have hprefix : ColoredTree.LeftPrefix C V := compareTree_prefix hp
  have hne : C≠V := compareTree_prefix_ne hp
  have hneq : U.eval G≠V.eval G := by
    classical
    by_cases he : U=C
    · rw [he]
      exact hprefix.strict_non_equal hG hne
    · obtain ⟨i,j,hij,a,hu,hc⟩ := U.mismatch_reach G hG C hshape he
      exact hsep i j hij a _ _ hu (hc.trans (hprefix.reach hG))
  dsimp [U,V] at hneq
  rwa [compareTree_eval,compareTree_eval] at hneq

/-- The complete conditional freeness statement for any separated family.
    Equality of evaluations is exactly existence of a common positive
    colored LD expansion, using the independently proved DJ comparator. -/
theorem separated_family_free {ι : Type} {G : ι→GoodRow}
    (hG : ∀ i, G i≠GoodRow.one) (hsep : SeparatedFamily G)
    (u v : C1ColoredComparison.ColoredTree ι) :
    u.eval GoodRow.app G=v.eval GoodRow.app G ↔
      ∃ w, C1ColoredComparison.ColoredTree.Fwd u w ∧ C1ColoredComparison.ColoredTree.Fwd v w := by
  have hld : ∀ x y z : GoodRow, x.app (y.app z)=(x.app y).app (x.app z) :=
    canonicalGoodAlgebra.ld
  constructor
  · intro he
    obtain ⟨u',v',hu,hv,hcomp⟩ := C1ColoredComparison.ColoredTree.colored_compare_with_prefix u v
    have h' : u'.eval GoodRow.app G=v'.eval GoodRow.app G := by
      rw [← C1ColoredComparison.ColoredTree.eval_fwd GoodRow.app hld G hu,
        ← C1ColoredComparison.ColoredTree.eval_fwd GoodRow.app hld G hv,he]
    rcases hcomp with hs | ⟨c,hp,hc⟩ | ⟨c,hp,hc⟩
    · have hshape : (compareTreeToLocal u').shape=(compareTreeToLocal v').shape := by
        rw [compareTree_shape,compareTree_shape,hs]
      have heq : compareTreeToLocal u'=compareTreeToLocal v' := by
        classical
        by_cases h : compareTreeToLocal u'=compareTreeToLocal v'
        · exact h
        · exfalso
          have hn := ColoredTree.same_shape_distinct hG hsep hshape h
          rw [compareTree_eval,compareTree_eval] at hn
          exact hn h'
      have hvu := compareTree_inj heq
      exact ⟨v',hvu ▸ hu,hv⟩
    · exact False.elim (compareTree_proper_shape_no_equal hG hsep hp hc h')
    · exact False.elim (compareTree_proper_shape_no_equal hG hsep hp hc h'.symm)
  · rintro ⟨w,hu,hv⟩
    exact (C1ColoredComparison.ColoredTree.eval_fwd GoodRow.app hld G hu).trans
      (C1ColoredComparison.ColoredTree.eval_fwd GoodRow.app hld G hv).symm

/-- Actual canonical Laver freeness for every family of pairwise eventually
    disjoint integer enumerations, with a nonempty block for each color. -/
theorem canonical_enumerated_family_free {ι : Type} (h : LT) (s : ι→Nat→Nat)
    (hs : ∀ i j k, j<k → s i j<s i k)
    (hpos : ∀ i, ∃ j, 0<indexEx (s i) j)
    (hdis : ∀ i j, i≠j → ∃ N, ∀ k, N≤k →
      (∃ a, s i a=k) → (∃ b, s j b=k) → False)
    (u v : C1ColoredComparison.ColoredTree ι) :
    u.eval GoodRow.app (enumeratedGenerators h s)=v.eval GoodRow.app (enumeratedGenerators h s) ↔
      ∃ w, C1ColoredComparison.ColoredTree.Fwd u w ∧ C1ColoredComparison.ColoredTree.Fwd v w := by
  apply separated_family_free
  · intro i
    obtain ⟨j,hj⟩ := hpos i
    exact blockGenerator_nonidentity h (indexEx (s i)) j hj
  · exact enumeratedGenerators_separated h s hs hpos hdis

#print axioms separated_family_free
#print axioms canonical_enumerated_family_free
end LaverTools.FiniteLD.Doubling
