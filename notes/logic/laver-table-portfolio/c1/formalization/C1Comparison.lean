import Lean
import C1CancellationFragment
namespace C1Comparison
open C1Interpolation C1Canonical C1CancellationFragment

-- Positive one-step LD rewrites only.
inductive FStep : Term → Term → Prop where
  | root (a b c : Term) : FStep (.app a (.app b c)) (.app (.app a b) (.app a c))
  | left {a b : Term} (c : Term) : FStep a b → FStep (.app a c) (.app b c)
  | right {a b : Term} (c : Term) : FStep a b → FStep (.app c a) (.app c b)

inductive Fwd : Term → Term → Prop where
  | refl (a : Term) : Fwd a a
  | cons {a b c : Term} : FStep a b → Fwd b c → Fwd a c

theorem Fwd.trans {a b c : Term} (h : Fwd a b) (g : Fwd b c) : Fwd a c := by
  induction h with
  | refl => exact g
  | cons h htail ih => exact Fwd.cons h (ih g)
theorem Fwd.single {a b : Term} (h : FStep a b) : Fwd a b := Fwd.cons h (Fwd.refl b)
theorem Fwd.left {a b : Term} (h : Fwd a b) (c : Term) : Fwd (.app a c) (.app b c) := by
  induction h with
  | refl => exact Fwd.refl _
  | cons h ht ih => exact Fwd.cons (FStep.left c h) ih
theorem Fwd.right {a b : Term} (h : Fwd a b) (c : Term) : Fwd (.app c a) (.app c b) := by
  induction h with
  | refl => exact Fwd.refl _
  | cons h ht ih => exact Fwd.cons (FStep.right c h) ih
theorem Fwd.app {a b c d : Term} (h : Fwd a b) (g : Fwd c d) :
    Fwd (.app a c) (.app b d) :=
  (h.left c).trans (g.right b)

theorem FStep.eqv {a b : Term} (h : FStep a b) : LDEq a b := by
  induction h with
  | root => exact LDEq.ld _ _ _
  | left c _ ih => exact LDEq.app ih (LDEq.refl c)
  | right c _ ih => exact LDEq.app (LDEq.refl c) ih
theorem Fwd.eqv {a b : Term} (h : Fwd a b) : LDEq a b := by
  induction h with
  | refl => exact LDEq.refl _
  | cons h ht ih => exact LDEq.trans h.eqv ih

-- Dehornoy's full development tensor and delta; see DJ Prop. 2.8.
def tensor (a : Term) : Term → Term
  | .x => .app a .x
  | .app b c => .app (tensor a b) (tensor a c)
def delta : Term → Term
  | .x => .x
  | .app a b => tensor (delta a) (delta b)

theorem app_tensor (a b : Term) : Fwd (.app a b) (tensor a b) := by
  induction b with
  | x => exact Fwd.refl _
  | app b c ib ic => exact Fwd.cons (FStep.root _ _ _) (ib.app ic)

theorem tensor_dist (a b c : Term) :
    Fwd (tensor a (tensor b c)) (tensor (tensor a b) (tensor a c)) := by
  induction c with
  | x =>
    exact app_tensor (tensor a b) (tensor a .x)
  | app c d ic id =>
    exact ic.app id

theorem tensor_left {a a' : Term} (h : Fwd a a') (b : Term) :
    Fwd (tensor a b) (tensor a' b) := by
  induction b with
  | x => exact h.left _
  | app c d ic id => exact ic.app id

theorem tensor_right_step (a : Term) {b c : Term} (h : FStep b c) :
    FStep (tensor a b) (tensor a c) := by
  induction h with
  | root => exact FStep.root _ _ _
  | left c h ih => exact FStep.left _ ih
  | right c h ih => exact FStep.right _ ih

theorem tensor_right (a : Term) {b c : Term} (h : Fwd b c) :
    Fwd (tensor a b) (tensor a c) := by
  induction h with
  | refl => exact Fwd.refl _
  | cons h ht ih => exact Fwd.cons (tensor_right_step a h) ih

theorem delta_reaches (a : Term) : Fwd a (delta a) := by
  induction a with
  | x => exact Fwd.refl _
  | app a b ia ib => exact (ia.app ib).trans (app_tensor _ _)

theorem delta_target {a b : Term} (h : FStep a b) : Fwd b (delta a) := by
  induction h with
  | root a b c =>
    have ha := delta_reaches a
    have hb := delta_reaches b
    have hc := delta_reaches c
    exact ((ha.app hb).trans (app_tensor _ _)).app
      ((ha.app hc).trans (app_tensor _ _)) |>.trans
      (tensor_right (delta a) (app_tensor (delta b) (delta c)))
  | left c h ih =>
    exact (ih.app (delta_reaches c)).trans (app_tensor _ _)
  | right c h ih =>
    exact ((delta_reaches c).app ih).trans (app_tensor _ _)

theorem delta_monotone_step {a b : Term} (h : FStep a b) : Fwd (delta a) (delta b) := by
  induction h with
  | root a b c => exact tensor_dist _ _ _
  | left c h ih => exact tensor_left ih _
  | right c h ih => exact tensor_right _ ih

theorem delta_monotone {a b : Term} (h : Fwd a b) : Fwd (delta a) (delta b) := by
  induction h with
  | refl => exact Fwd.refl _
  | cons h ht ih => exact (delta_monotone_step h).trans ih

-- Turn any symmetric conversion into a positive expansion to an iterated
-- full development of its target.
def deltaIter : Nat → Term → Term
  | 0,t => t
  | n+1,t => delta (deltaIter n t)

theorem rewrite_delta {a b : Term} (h : Rewrite a b) : Fwd a (delta b) := by
  induction h with
  | forward a b c =>
    exact (Fwd.single (FStep.root a b c)).trans (delta_reaches _)
  | backward a b c => exact delta_target (FStep.root a b c)
  | left c h ih =>
    exact (ih.app (delta_reaches c)).trans (app_tensor _ _)
  | right c h ih =>
    exact ((delta_reaches c).app ih).trans (app_tensor _ _)

theorem steps_delta {n : Nat} {a b : Term} (h : Steps n a b) :
    Fwd a (deltaIter n b) := by
  induction h with
  | nil => exact Fwd.refl _
  | cons h ht ih => exact (rewrite_delta h).trans (delta_monotone ih)

theorem iter_extend (a : Term) (n m : Nat) :
    Fwd (deltaIter n a) (deltaIter (n+m) a) := by
  induction m with
  | zero => exact Fwd.refl _
  | succ m ih => exact ih.trans (delta_reaches _)

theorem iter_mono {a : Term} {n m : Nat} (h : n ≤ m) :
    Fwd (deltaIter n a) (deltaIter m a) := by
  have e : n+(m-n)=m := by omega
  rw [← e]
  exact iter_extend a n (m-n)

-- Any two terms equal to a fixed third term have common positive expansion.
theorem common_reduct {a b c : Term} (ha : LDEq a c) (hb : LDEq b c) :
    ∃ q : Term, Fwd a q ∧ Fwd b q := by
  obtain ⟨n,pa⟩ := eqv_steps ha
  obtain ⟨m,pb⟩ := eqv_steps hb
  refine ⟨deltaIter (max n m) c, ?_, ?_⟩
  · exact (steps_delta pa).trans (iter_mono (Nat.le_max_left _ _))
  · exact (steps_delta pb).trans (iter_mono (Nat.le_max_right _ _))

#print axioms delta_target
#print axioms common_reduct

abbrev Prefix := StrictLeft Term.app

theorem prefix_app_iff (a b c : Term) :
    Prefix a (.app b c) ↔ a=b ∨ Prefix a b := by
  constructor
  · intro h
    cases h with
    | one => exact Or.inl rfl
    | tail _ h => exact Or.inr h
  · rintro (he | h)
    · subst b
      exact StrictLeft.one _ _
    · exact StrictLeft.tail c h

theorem prefix_trans {a b c : Term} (h : Prefix a b) (g : Prefix b c) : Prefix a c := by
  induction g with
  | one d => exact StrictLeft.tail d h
  | tail d g ih => exact StrictLeft.tail d ih

theorem prefix_step {b c : Term} (h : FStep b c) {a : Term} (p : Prefix a b) :
    ∃ a' : Term, Fwd a a' ∧ Prefix a' c := by
  induction h generalizing a with
  | root x y z =>
    have hp := (prefix_app_iff _ _ _).mp p
    refine ⟨a,Fwd.refl _,?_⟩
    · apply (prefix_app_iff _ _ _).mpr
      right
      exact (prefix_app_iff _ _ _).mpr hp
  | left d h ih =>
    rcases (prefix_app_iff _ _ _).mp p with he | hp
    · subst a
      exact ⟨_,Fwd.single h,StrictLeft.one _ _⟩
    · obtain ⟨a',ha,hp'⟩ := ih hp
      exact ⟨a',ha,StrictLeft.tail d hp'⟩
  | right d h ih =>
    have hp := (prefix_app_iff _ _ _).mp p
    exact ⟨a,Fwd.refl _,(prefix_app_iff _ _ _).mpr hp⟩

theorem prefix_reduct {b c : Term} (h : Fwd b c) {a : Term} (p : Prefix a b) :
    ∃ a' : Term, Fwd a a' ∧ Prefix a' c := by
  induction h generalizing a with
  | refl => exact ⟨a,Fwd.refl _,p⟩
  | cons h ht ih =>
    obtain ⟨a',ha,hp⟩ := prefix_step h p
    obtain ⟨a'',ha',hp'⟩ := ih hp
    exact ⟨a'',ha.trans ha',hp'⟩

theorem prefix_compare (c : Term) {a b : Term} (p : Prefix a c) (q : Prefix b c) :
    a=b ∨ Prefix a b ∨ Prefix b a := by
  induction c generalizing a b with
  | x => cases p
  | app c d ic id =>
    rcases (prefix_app_iff _ _ _).mp p with ha | ha
    · rcases (prefix_app_iff _ _ _).mp q with hb | hb
      · exact Or.inl (ha.trans hb.symm)
      · subst a
        exact Or.inr (Or.inr hb)
    · rcases (prefix_app_iff _ _ _).mp q with hb | hb
      · subst b
        exact Or.inr (Or.inl ha)
      · exact ic ha hb

theorem word_prefix {a b : Term} (h : Prefix a b) :
    StrictLeft freeMul (word a) (word b) := by
  induction h with
  | one c => rw [← freeMul_word]; exact StrictLeft.one _ _
  | tail c h ih => rw [← freeMul_word]; exact StrictLeft.tail (word c) ih

-- DJ Theorem 2.3 using full development and herringbone absorption.
theorem word_comparison (a b : Term) :
    word a=word b ∨ StrictLeft freeMul (word a) (word b) ∨
      StrictLeft freeMul (word b) (word a) := by
  let k := max a.depth b.depth
  have ha : a.depth ≤ k := Nat.le_max_left _ _
  have hb : b.depth ≤ k := Nat.le_max_right _ _
  have ea : word (.app a (herring k)) = word (herring (k+1)) := by
    rw [← free_eval (.app a (herring k)), ← free_eval (herring (k+1))]
    change freeMul (Term.eval freeMul freeX a) (Term.eval freeMul freeX (herring k)) =
      Term.eval freeMul freeX (herring (k+1))
    rw [eval_herring,eval_herring]
    exact depth_absorb freeMul free_ld freeX a k ha
  have eb : word (.app b (herring k)) = word (herring (k+1)) := by
    rw [← free_eval (.app b (herring k)), ← free_eval (herring (k+1))]
    change freeMul (Term.eval freeMul freeX b) (Term.eval freeMul freeX (herring k)) =
      Term.eval freeMul freeX (herring (k+1))
    rw [eval_herring,eval_herring]
    exact depth_absorb freeMul free_ld freeX b k hb
  obtain ⟨q,pa,pb⟩ := common_reduct (Quotient.exact ea) (Quotient.exact eb)
  obtain ⟨a',ha',qa⟩ := prefix_reduct pa (StrictLeft.one _ _)
  obtain ⟨b',hb',qb⟩ := prefix_reduct pb (StrictLeft.one _ _)
  have ea' : word a=word a' := Quotient.sound ha'.eqv
  have eb' : word b=word b' := Quotient.sound hb'.eqv
  rw [ea',eb']
  rcases prefix_compare q qa qb with e | h | h
  · exact Or.inl (congrArg word e)
  · exact Or.inr (Or.inl (word_prefix h))
  · exact Or.inr (Or.inr (word_prefix h))

theorem free_comparison : Trichotomy freeMul := by
  intro a b
  induction a using Quotient.inductionOn with
  | _ x =>
    induction b using Quotient.inductionOn with
    | _ y => exact word_comparison x y

theorem free_cancel_of_irreflex (h : Irreflex freeMul) : FreeCancellation :=
  free_cancellation_of_order free_comparison h

#print axioms free_comparison
#print axioms free_cancel_of_irreflex

-- Reusable bridge to Dehornoy's acyclic LD model theorem: every homomorphism
-- preserves nonempty left-application chains, so a single model suffices.
universe u v
variable {α : Type u} {β : Type v}
variable (op : α → α → α) (o : β → β → β)
variable (f : α → β) (hom : ∀ a b, f (op a b) = o (f a) (f b))

include hom in
theorem map_strict {a b : α} (h : StrictLeft op a b) :
    StrictLeft o (f a) (f b) := by
  induction h with
  | one b => rw [hom]; exact StrictLeft.one _ _
  | tail c h ih => rw [hom]; exact StrictLeft.tail _ ih

variable (ld : ∀ a b c : β, o a (o b c) = o (o a b) (o a c))
include ld in
theorem free_irr_of_model (x : β) (h : Irreflex o) : Irreflex freeMul := by
  intro a ha
  exact h (freeDesc o ld x a)
    (map_strict freeMul o (freeDesc o ld x) (freeDesc_mul o ld x) ha)

include ld in
theorem free_eval_injective_of_model (x : β) (h : Irreflex o) :
    Function.Injective (freeDesc o ld x) := by
  intro a b he
  rcases free_comparison a b with hab | hab | hba
  · exact hab
  · have ht := map_strict freeMul o (freeDesc o ld x) (freeDesc_mul o ld x) hab
    rw [he] at ht
    exact False.elim (h _ ht)
  · have ht := map_strict freeMul o (freeDesc o ld x) (freeDesc_mul o ld x) hba
    rw [he] at ht
    exact False.elim (h _ ht)

include ld in
theorem free_cancel_of_model (x : β) (h : Irreflex o) : FreeCancellation :=
  free_cancel_of_irreflex (free_irr_of_model o ld x h)

#print axioms free_eval_injective_of_model
#print axioms free_cancel_of_model
end C1Comparison

