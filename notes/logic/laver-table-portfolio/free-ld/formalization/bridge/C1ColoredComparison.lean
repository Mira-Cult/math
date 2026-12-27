import Lean
import C1Comparison
namespace C1ColoredComparison
open C1Interpolation C1Canonical C1CancellationFragment
universe u

inductive ColoredTree (ι : Type u) where
  | leaf : ι → ColoredTree ι
  | node : ColoredTree ι → ColoredTree ι → ColoredTree ι

namespace ColoredTree
variable {ι : Type u}
def shape : ColoredTree ι → Term
  | .leaf _ => .x
  | .node a b => .app a.shape b.shape

def first : ColoredTree ι → ι
  | .leaf i => i
  | .node a _ => a.first

def herringColor (i : ι) : Nat → ColoredTree ι
  | 0 => .leaf i
  | n+1 => .node (.leaf i) (herringColor i n)
theorem shape_herring (i : ι) (n : Nat) : (herringColor i n).shape = herring n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [herringColor,shape,herring,ih]

inductive FStep : ColoredTree ι → ColoredTree ι → Prop where
  | root (a b c : ColoredTree ι) : FStep (.node a (.node b c)) (.node (.node a b) (.node a c))
  | left {a b : ColoredTree ι} (c : ColoredTree ι) : FStep a b → FStep (.node a c) (.node b c)
  | right {a b : ColoredTree ι} (c : ColoredTree ι) : FStep a b → FStep (.node c a) (.node c b)

inductive Fwd : ColoredTree ι → ColoredTree ι → Prop where
  | refl (a : ColoredTree ι) : Fwd a a
  | cons {a b c : ColoredTree ι} : FStep a b → Fwd b c → Fwd a c

theorem Fwd.trans {a b c : ColoredTree ι} (h : Fwd a b) (g : Fwd b c) : Fwd a c := by
  induction h with
  | refl => exact g
  | cons h ht ih => exact Fwd.cons h (ih g)
theorem Fwd.single {a b : ColoredTree ι} (h : FStep a b) : Fwd a b :=
  Fwd.cons h (Fwd.refl b)

theorem erase_step {a b : ColoredTree ι} (h : FStep a b) :
    C1Comparison.FStep a.shape b.shape := by
  induction h with
  | root => exact C1Comparison.FStep.root _ _ _
  | left _ _ ih => exact C1Comparison.FStep.left _ ih
  | right _ _ ih => exact C1Comparison.FStep.right _ ih

theorem erase_fwd {a b : ColoredTree ι} (h : Fwd a b) :
    C1Comparison.Fwd a.shape b.shape := by
  induction h with
  | refl => exact C1Comparison.Fwd.refl _
  | cons h ht ih => exact C1Comparison.Fwd.cons (erase_step h) ih

-- Every positive uncolored step lifts from any coloring of its input.
-- The duplicated left subtree carries exactly its original coloring.
theorem lift_step {a b : Term} (h : C1Comparison.FStep a b)
    (t : ColoredTree ι) (ht : t.shape=a) :
    ∃ t' : ColoredTree ι, FStep t t' ∧ t'.shape=b := by
  induction h generalizing t with
  | root a b c =>
    cases t with
    | leaf i => cases ht
    | node u v =>
      cases v with
      | leaf i => simp [shape] at ht
      | node v w =>
        have he : u.shape=a ∧ v.shape=b ∧ w.shape=c := by
          simpa [shape] using ht
        exact ⟨.node (.node u v) (.node u w),FStep.root u v w,by simp [shape,he.1,he.2.1,he.2.2]⟩
  | @left a b c h ih =>
    cases t with
    | leaf i => cases ht
    | node u v =>
      have he : u.shape=a ∧ v.shape=c := by simpa [shape] using ht
      obtain ⟨u',hu',heu⟩ := ih u he.1
      exact ⟨.node u' v,FStep.left v hu',by simp [shape,heu,he.2]⟩
  | @right a b c h ih =>
    cases t with
    | leaf i => cases ht
    | node u v =>
      have he : u.shape=c ∧ v.shape=a := by simpa [shape] using ht
      obtain ⟨v',hv',hev⟩ := ih v he.2
      exact ⟨.node u v',FStep.right u hv',by simp [shape,he.1,hev]⟩

theorem lift_fwd {a b : Term} (h : C1Comparison.Fwd a b)
    (t : ColoredTree ι) (ht : t.shape=a) :
    ∃ t' : ColoredTree ι, Fwd t t' ∧ t'.shape=b := by
  induction h generalizing t with
  | refl => exact ⟨t,Fwd.refl _,ht⟩
  | cons h ht' ih =>
    obtain ⟨t',hstep,hs⟩ := lift_step h t ht
    obtain ⟨t'',hrest,hfinal⟩ := ih t' hs
    exact ⟨t'',Fwd.cons hstep hrest,hfinal⟩

abbrev Prefix : ColoredTree ι → ColoredTree ι → Prop := StrictLeft ColoredTree.node

theorem prefix_node_iff (a b c : ColoredTree ι) :
    Prefix a (.node b c) ↔ a=b ∨ Prefix a b := by
  constructor
  · intro h
    cases h with
    | one => exact Or.inl rfl
    | tail _ h => exact Or.inr h
  · rintro (he | h)
    · subst b
      exact StrictLeft.one _ _
    · exact StrictLeft.tail c h

theorem erase_prefix {a b : ColoredTree ι} (h : Prefix a b) :
    C1Comparison.Prefix a.shape b.shape := by
  induction h with
  | one => exact StrictLeft.one _ _
  | tail c h ih => exact StrictLeft.tail c.shape ih

-- Preserve the actual colored prefix through the same expansion path.
-- This is strictly stronger than comparing erased subtrees alone.
theorem prefix_step {b c : ColoredTree ι} (h : FStep b c) {a : ColoredTree ι}
    (p : Prefix a b) : ∃ a' : ColoredTree ι, Fwd a a' ∧ Prefix a' c := by
  induction h generalizing a with
  | root x y z =>
    have hp := (prefix_node_iff _ _ _).mp p
    refine ⟨a,Fwd.refl _,?_⟩
    apply (prefix_node_iff _ _ _).mpr
    right
    exact (prefix_node_iff _ _ _).mpr hp
  | left d h ih =>
    rcases (prefix_node_iff _ _ _).mp p with he | hp
    · subst a
      exact ⟨_,Fwd.single h,StrictLeft.one _ _⟩
    · obtain ⟨a',ha,hp'⟩ := ih hp
      exact ⟨a',ha,StrictLeft.tail d hp'⟩
  | right d h ih =>
    have hp := (prefix_node_iff _ _ _).mp p
    exact ⟨a,Fwd.refl _,(prefix_node_iff _ _ _).mpr hp⟩

theorem prefix_fwd {b c : ColoredTree ι} (h : Fwd b c) {a : ColoredTree ι}
    (p : Prefix a b) : ∃ a' : ColoredTree ι, Fwd a a' ∧ Prefix a' c := by
  induction h generalizing a with
  | refl => exact ⟨a,Fwd.refl _,p⟩
  | cons h ht ih =>
    obtain ⟨a',ha,hp⟩ := prefix_step h p
    obtain ⟨a'',ha',hp'⟩ := ih hp
    exact ⟨a'',ha.trans ha',hp'⟩

-- If an erased subshape is a strict prefix, extract its actual coloring
-- in a given larger tree, not a fabricated coloring.
theorem lift_prefix (t : ColoredTree ι) (a : Term)
    (h : C1Comparison.Prefix a t.shape) :
    ∃ c : ColoredTree ι, c.shape=a ∧ Prefix c t := by
  induction t with
  | leaf i => cases h
  | node t u it iu =>
    change C1Comparison.Prefix a (.app t.shape u.shape) at h
    rcases (C1Comparison.prefix_app_iff _ _ _).mp h with he | hp
    · exact ⟨t,he.symm,StrictLeft.one _ _⟩
    · obtain ⟨c,hc,hp'⟩ := it hp
      exact ⟨c,hc,StrictLeft.tail u hp'⟩

-- Any two padded uncolored terms reach one common shape by DJ comparison's
-- positive full development. Both paths are then lifted to colored syntax.
theorem padded_common_shape (a b : ColoredTree ι) :
    let k := max a.shape.depth b.shape.depth
    ∃ u v : ColoredTree ι,
      Fwd (.node a (herringColor a.first k)) u ∧
      Fwd (.node b (herringColor a.first k)) v ∧ u.shape=v.shape := by
  let k := max a.shape.depth b.shape.depth
  have ha : a.shape.depth≤k := Nat.le_max_left _ _
  have hb : b.shape.depth≤k := Nat.le_max_right _ _
  have hAbs (t : Term) (h : t.depth≤k) :
      LDEq (.app t (herring k)) (herring (k+1)) := by
    have he : word (.app t (herring k)) = word (herring (k+1)) := by
      rw [← free_eval (.app t (herring k)), ← free_eval (herring (k+1))]
      change freeMul (Term.eval freeMul freeX t) (Term.eval freeMul freeX (herring k)) =
        Term.eval freeMul freeX (herring (k+1))
      rw [eval_herring,eval_herring]
      exact depth_absorb freeMul free_ld freeX t k h
    exact Quotient.exact he
  obtain ⟨q,hl,hr⟩ := C1Comparison.common_reduct (hAbs a.shape ha) (hAbs b.shape hb)
  have ea : (.node a (herringColor a.first k) : ColoredTree ι).shape =
    .app a.shape (herring k) := by simp [shape,shape_herring]
  have eb : (.node b (herringColor a.first k) : ColoredTree ι).shape =
    .app b.shape (herring k) := by simp [shape,shape_herring]
  obtain ⟨u,hu,hsu⟩ := lift_fwd hl _ ea
  obtain ⟨v,hv,hsv⟩ := lift_fwd hr _ eb
  exact ⟨u,v,hu,hv,hsu.trans hsv.symm⟩

-- Retain the actual colored expansions of the operands as prefixes of two
-- larger trees with the same shape. No conclusion of colored equality.
theorem colored_prefix_common (a b : ColoredTree ι) :
    ∃ a' b' u v : ColoredTree ι,
      Fwd a a' ∧ Fwd b b' ∧ Prefix a' u ∧ Prefix b' v ∧ u.shape=v.shape := by
  obtain ⟨u,v,hu,hv,he⟩ := padded_common_shape a b
  obtain ⟨a',ha,hpa⟩ := prefix_fwd hu (StrictLeft.one _ _)
  obtain ⟨b',hb,hpb⟩ := prefix_fwd hv (StrictLeft.one _ _)
  exact ⟨a',b',u,v,ha,hb,hpa,hpb,he⟩

theorem colored_compare (a b : ColoredTree ι) :
    ∃ a' b' : ColoredTree ι, Fwd a a' ∧ Fwd b b' ∧
      (a'.shape=b'.shape ∨ C1Comparison.Prefix a'.shape b'.shape ∨
        C1Comparison.Prefix b'.shape a'.shape) := by
  obtain ⟨a',b',u,v,ha,hb,hpa,hpb,he⟩ := colored_prefix_common a b
  have pa := erase_prefix hpa
  have pb := erase_prefix hpb
  rw [← he] at pb
  exact ⟨a',b',ha,hb,C1Comparison.prefix_compare _ pa pb⟩


-- The prefix in the proper-shape cases is the actual colored subterm of
-- the larger expanded term, with exactly the smaller erased shape.
theorem colored_compare_with_prefix (a b : ColoredTree ι) :
    ∃ a' b' : ColoredTree ι, Fwd a a' ∧ Fwd b b' ∧
      (a'.shape=b'.shape ∨
       (∃ c : ColoredTree ι, Prefix c b' ∧ c.shape=a'.shape) ∨
       (∃ c : ColoredTree ι, Prefix c a' ∧ c.shape=b'.shape)) := by
  obtain ⟨a',b',ha,hb,h⟩ := colored_compare a b
  refine ⟨a',b',ha,hb,?_⟩
  rcases h with he | hp | hp
  · exact Or.inl he
  · obtain ⟨c,hc,hp'⟩ := lift_prefix b' a'.shape hp
    exact Or.inr (Or.inl ⟨c,hp',hc⟩)
  · obtain ⟨c,hc,hp'⟩ := lift_prefix a' b'.shape hp
    exact Or.inr (Or.inr ⟨c,hp',hc⟩)

-- Evaluation in any concrete LD algebra; color labels are preserved by
-- every positive expansion and no recoloring is permitted.
universe v
variable {α : Type v}
def eval (op : α → α → α) (g : ι → α) : ColoredTree ι → α
  | .leaf i => g i
  | .node a b => op (eval op g a) (eval op g b)

theorem eval_step (op : α → α → α)
    (ld : ∀ x y z : α, op x (op y z) = op (op x y) (op x z))
    (g : ι → α) {a b : ColoredTree ι} (h : FStep a b) :
    eval op g a=eval op g b := by
  induction h with
  | root => exact ld _ _ _
  | left _ _ ih => simp [eval,ih]
  | right _ _ ih => simp [eval,ih]

theorem eval_fwd (op : α → α → α)
    (ld : ∀ x y z : α, op x (op y z) = op (op x y) (op x z))
    (g : ι → α) {a b : ColoredTree ι} (h : Fwd a b) :
    eval op g a=eval op g b := by
  induction h with
  | refl => rfl
  | cons h ht ih => exact (eval_step op ld g h).trans ih

theorem eval_prefix (op : α → α → α) (g : ι → α)
    {a b : ColoredTree ι} (h : Prefix a b) :
    StrictLeft op (eval op g a) (eval op g b) := by
  induction h with
  | one => exact StrictLeft.one _ _
  | tail c h ih => exact StrictLeft.tail (eval op g c) ih

#print axioms colored_compare_with_prefix
#print axioms eval_fwd
#print axioms lift_fwd
#print axioms prefix_fwd
#print axioms colored_prefix_common
#print axioms colored_compare
end ColoredTree
end C1ColoredComparison

