import PAPowers
import PAFence
/-! Interleave the tower family with arbitrarily certified arithmetic
presentations. The target index is computed before any response.
The embedding and the choice of labels are existential. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Fib

namespace Powers
open BeeperPA.Ordinal Aperture.Bridge

def maps (A B : Unary.Edge) : Prop :=
  ∃ f : Nat → Nat, ∀ y x, A y x = true → B (f y) (f x) = true

def ladder (r : PR 2) : Unary.Edge := fun y x => decide (test r y x ≠ 0)

theorem liftOld (r : PR 2) (i j) : ladder r i j = true ↔ Code.Old r i j := by
  rw [ladder,decide_eq_true_eq]; rfl

theorem lookup (n : Nat) (i j : Nat) :
    earlier n i j = true ↔ Code.Old (program n) i j := by
  rw [(exactRank n).2.2.2.1]
  exact ((sheet n).order i j).symm

theorem upTau (n : Nat) : E0.tau n < E0.tau (n+1) := by
  induction n with
  | zero => rfl
  | succ n h => exact Rank.powStrict h

theorem point (n : Nat) :
    ∃ f : E0 → Nat, ∀ a, a < E0.tau (n+2) → mark n (f a) = a := by
  have t (a : E0) : ∃ i, a < E0.tau (n+2) → mark n i = a := by
    by_cases h : a < E0.tau (n+2)
    · obtain ⟨i,b⟩ := (sheet n).onto _ h
      exact ⟨i,fun _ => b⟩
    · exact ⟨0,fun z => (h z).elim⟩
  exact ⟨fun a => Classical.choose (t a), fun a => Classical.choose_spec (t a)⟩

theorem containsPrevious (n : Nat) : Contains (earlier (n+1)) (E0.tau (n+2)) := by
  obtain ⟨f,s⟩ := point (n+1)
  refine ⟨f,fun a b u v => ?_⟩
  have h : b < E0.tau (n+1+2) := by
    rcases E0.le_iff_lt_or_eq.mp v with l|rfl
    · exact E0.lt_trans l (upTau _)
    exact upTau _
  rw [(exactRank _).2.2.2.1,s b h,s a (E0.lt_trans u h)]
  exact u

variable {E : Unary.Edge} {e : PA.Form} {ρ : Env}

def index (p : Cert (TI e)) := allowance p + 3

theorem span (p : Cert (TI e)) (d : Directed E e ρ) :
    maps E (earlier (index p)) ∧ ¬ maps (earlier (index p)) E := by
  constructor
  · obtain ⟨f,b,s⟩ := boundedOf p d
    obtain ⟨g,t⟩ := point (index p)
    have h (i : Nat) : mark (index p) (g (f i)) = f i :=
      t _ (E0.lt_trans (b i) (upTau _))
    refine ⟨fun i => g (f i),fun y x m => ?_⟩
    rw [(exactRank _).2.2.2.1,h,h]; exact s y x m
  rintro ⟨f,s⟩
  obtain ⟨c,t⟩ := containsPrevious (allowance p+2)
  exact excludes p d ⟨fun a => f (c a),fun u v l h => s _ _ (t u v l h)⟩

theorem actual (r : PR 2) (lin : Code.Linear r)
    (h : ∀ η : Env, e.holds η ↔ Code.Old r (η 0) (η 1)) (p : Cert (TI e)) :
    (∃ f : Nat → Nat, (∀ x y, f x = f y → x=y) ∧
      ∀ x y, Code.Old r x y ↔ Code.Old (program (index p)) (f x) (f y)) ∧
    ¬ maps (earlier (index p)) (ladder r) := by
  have d : Directed (ladder r) e (fun _ => 0) := by
    intro x y b
    rw [h]
    exact (liftOld r y x).mp b
  obtain ⟨⟨f,v⟩,z⟩ := span p d
  have m (x y) (b : Code.Old r x y) : Code.Old (program (index p)) (f x) (f y) :=
    (lookup ..).mp (v _ _ ((liftOld ..).mpr b))
  let a := linear (index p)
  refine ⟨⟨f,?_,fun x y => ⟨m _ _,fun q => ?_⟩⟩,z⟩
  · intro x y t
    rcases lin.order x y with l|l|l
    · have s := m _ _ l; rw [t] at s; exact (a.ne _ s).elim
    · exact l
    have s := m _ _ l; rw [t] at s; exact (a.ne _ s).elim
  · rcases lin.order x y with l|rfl|l
    · exact l
    · exact (a.ne _ q).elim
    exact (a.ne _ (a.trans q (m _ _ l))).elim

def Source (r : PR 2) :=
  Code.Linear r ∧ (∀ x y, test r x y = 0 ∨ test r x y = 1) ∧
    ∃ e : PA.Form, Remap.Clean e ∧
      (∀ η : Env, e.holds η ↔ Code.Old r (η 0) (η 1)) ∧ Derives (TI e)

theorem member (n : Nat) : Source (program n) :=
  ⟨linear n,binary n,formula n,names n,(stage n).agree,proved n⟩

theorem sameBounds (B : Unary.Edge) :
    (∀ n, maps (earlier n) B) ↔ (∀ r, Source r → maps (ladder r) B) := by
  constructor
  · rintro h r ⟨l,_,e,_,w,t⟩
    obtain ⟨p⟩ := certificate.mpr t
    obtain ⟨f,_,u⟩ := (actual r l w p).1
    obtain ⟨g,v⟩ := h (index p)
    exact ⟨fun x => g (f x), fun y x q =>
      v _ _ ((lookup ..).mpr ((u y x).mp ((liftOld ..).mp q)))⟩
  intro h n
  obtain ⟨f,v⟩ := h _ (member n)
  exact ⟨f,fun y x q => v _ _ ((liftOld ..).mpr ((lookup ..).mp q))⟩

#print axioms index
#print axioms span
#print axioms actual
#print axioms sameBounds
end Powers
end PALogic.Spec.PA.Unary.Fib
