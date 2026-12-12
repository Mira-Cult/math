import Std

/-! Long unary annotations with separate name spaces for all finite grades.
Hereditary substitution recurses on grade, then on syntax. -/
namespace Aperture.Tier

/-- Every positive argument is long. In app j f u the head has grade j+1.
When j = 0, u is its proper operand. When j = k+1, u is the proper
body of the positive operand and lies under one fresh grade-k variable. -/
inductive Ty where
  | ground
  | var (i : Nat)
  | arr (u v : Ty)
  | all (j : Nat) (u : Ty)
  | app (j f : Nat) (u : Ty)
  deriving DecidableEq, Repr

abbrev Rename := Nat → Nat → Nat
def up (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => r i + 1

def lift (r : Rename) (j : Nat) : Rename :=
  fun k => if j = k then up (r k) else r k

def under (r : Rename) : Nat → Rename
  | 0 => r
  | j+1 => lift r j

def bump (j : Nat) : Rename := fun k i => if j = k then i+1 else i

def rename (r : Rename) : Ty → Ty
  | .ground => .ground
  | .var i => .var (r 0 i)
  | .arr u v => .arr (rename r u) (rename r v)
  | .all k u => .all k (rename (lift r k) u)
  | .app k f u => .app k (r (k+1) f) (rename (under r k) u)

def lower (c i : Nat) := if c < i then i-1 else i
def raised (j c k : Nat) := if j = k then c+1 else c
def localCut (j c : Nat) : Nat → Nat
  | 0 => c
  | k+1 => raised j c k

def operand (j k : Nat) (a : Ty) := rename (under (bump k) j) a
def argOperand (j : Nat) (a : Ty) : Nat → Ty
  | 0 => a
  | k+1 => operand j k a

def splice (j : Nat) (act : Ty → Ty → Ty) : Nat → Ty → Ty → Ty
  | _, _, .ground => .ground
  | c, a, .var i => if j = 0 then
      if c = i then a else .var (lower c i) else .var i
  | c, a, .arr u v => .arr (splice j act c a u) (splice j act c a v)
  | c, a, .all k u =>
      .all k (splice j act (raised j c k) (operand j k a) u)
  | c, a, .app k f u =>
      let v := splice j act (localCut j c k) (argOperand j a k) u
      if j = k+1 then
        if c = f then act a v else .app k (lower c f) v
      else .app k f v

def inst : Nat → Nat → Ty → Ty → Ty
  | 0 => splice 0 (fun a _ => a)
  | j+1 => splice (j+1) (fun a v => inst j 0 v a)

def Obj (A : Type) : Nat → Type
  | 0 => A
  | j+1 => Obj A j → A

abbrev Dict (A : Type) := (j : Nat) → Nat → Obj A j

variable {A : Type} {Γ Δ : Dict A} {k j c : Nat}
def push (Γ : Dict A) (j : Nat) (x : Obj A j) : Dict A :=
  fun k => if h : j = k then fun
    | 0 => h ▸ x
    | i+1 => Γ k i
    else Γ k

@[simp] theorem push0 (Γ : Dict A) (j : Nat) (x : Obj A j) :
    push Γ j x j 0 = x := by simp [push]

@[simp] theorem pushS (Γ : Dict A) (j : Nat) (x : Obj A j) (i : Nat) :
    push Γ j x j (i+1) = Γ j i := by simp [push]

theorem pushN (Γ : Dict A) (x : Obj A j) (e : j ≠ k) :
    push Γ j x k = Γ k := by simp [push,e]

def arg (f : Dict A → A) (Γ : Dict A) : (j : Nat) → Obj A j
  | 0 => f Γ
  | j+1 => fun x => f (push Γ j x)

structure Alg (A : Type) where
  base : A
  arrow : A → A → A
  forallR : (j : Nat) → (Obj A j → A) → A
  ap : (k : Nat) → Obj A (k+1) → Obj A k → A

def sem (B : Alg A) : Ty → Dict A → A
  | .ground, _ => B.base
  | .var i, Γ => Γ 0 i
  | .arr u v, Γ => B.arrow (sem B u Γ) (sem B v Γ)
  | .all k u, Γ => B.forallR k fun x => sem B u (push Γ k x)
  | .app k f u, Γ => B.ap k (Γ (k+1) f) (arg (sem B u) Γ k)

def Via (r : Rename) (Γ Δ : Dict A) := ∀ k i, Δ k (r k i) = Γ k i

theorem Via.lifted {r} (h : Via r Γ Δ) (x : Obj A j) :
    Via (lift r j) (push Γ j x) (push Δ j x) := by
  intro k i
  by_cases e : j = k
  · subst k; cases i <;> simp [lift,up]
    exact h _ _
  · rw [pushN _ _ e,pushN _ _ e]; simp [lift,e,h k i]

theorem Via.bumped (Γ : Dict A) (j : Nat) (x : Obj A j) :
    Via (bump j) Γ (push Γ j x) := by
  intro k i
  by_cases e : j = k
  · subst k; simp [bump]
  · rw [pushN _ _ e]; simp [bump,e]

variable {r : Rename} {B : Alg A}

theorem viaSem (B : Alg A) (h : Via r Γ Δ) (u : Ty) :
    sem B (rename r u) Δ = sem B u Γ := by
  induction u generalizing r Γ Δ with
  | ground => rfl
  | var i => exact h 0 i
  | arr u v i j => rw [rename,sem,sem,i h,j h]
  | all k u ih =>
    rw [rename,sem,sem]
    apply congrArg (B.forallR k)
    funext x; exact ih (h.lifted x)
  | app k f u ih =>
    rw [rename,sem,sem,h (k+1) f]
    apply congrArg (B.ap k _)
    cases k with
    | zero => exact ih h
    | succ k => funext x; exact ih (h.lifted x)

theorem viaArg (B : Alg A) (h : Via r Γ Δ) (u : Ty) (j : Nat) :
    arg (sem B (rename (under r j) u)) Δ j = arg (sem B u) Γ j := by
  cases j with
  | zero => exact viaSem B h u
  | succ k => funext x; exact viaSem B (h.lifted x) u

structure Place (Γ Δ : Dict A) (j c : Nat) (y : Obj A j) : Prop where
  main : ∀ i, Γ j i = if c = i then y else Δ j (lower c i)
  side : ∀ k, j ≠ k → Γ k = Δ k

variable {y : Obj A j}

theorem place (Γ : Dict A) (j : Nat) (y : Obj A j) : Place (push Γ j y) Γ j 0 y := by
  constructor
  · intro i; cases i <;> simp [lower]
  · exact fun _ e => pushN _ _ e

theorem Place.lifted (h : Place Γ Δ j c y) (k : Nat) (x : Obj A k) :
    Place (push Γ k x) (push Δ k x) j (raised j c k) y := by
  constructor
  · intro i
    by_cases e : j = k
    · subst k
      cases i with
      | zero => simp [raised,lower]
      | succ i =>
        have g : lower (c+1) (i+1) = lower c i + 1 := by unfold lower; split <;> split <;> omega
        simp [raised,g,h.main]
    · rw [pushN _ _ (Ne.symm e),pushN _ _ (Ne.symm e)]
      simp [raised,e,h.main]
  · intro l hl
    by_cases e : k = l
    · subst l; funext i; cases i <;> simp [h.side k hl]
    · rw [pushN _ _ e,pushN _ _ e,h.side l hl]

theorem Place.operand (h : Place Γ Δ j c (arg (sem B a) Δ j)) (k : Nat) (x : Obj A k) :
    Place (push Γ k x) (push Δ k x) j (raised j c k)
      (arg (sem B (operand j k a)) (push Δ k x) j) := by
  rw [Tier.operand,viaArg B (Via.bumped Δ k x)]; exact h.lifted _ _

def Strict (B : Alg A) := ∀ k F u, B.ap k F u = F u

def Reduces (B : Alg A) (j : Nat) (act : Ty → Ty → Ty) :=
  ∀ k, j = k+1 → ∀ a v Δ,
    sem B (act a v) Δ = sem B a (push Δ k (arg (sem B v) Δ k))

theorem semSplice (hb : Strict B) {act} (ha : Reduces B j act)
    (h : Place Γ Δ j c (arg (sem B a) Δ j)) (u : Ty) :
    sem B (splice j act c a u) Δ = sem B u Γ := by
  induction u generalizing c a Γ Δ with
  | ground => rfl
  | var i =>
    by_cases e : j = 0
    · subst j
      rw [splice,sem,h.main i]
      split <;> first | rfl | skip
      · split <;> rfl
      · contradiction
    · rw [splice,sem,h.side 0 e,ite_eq_right e]; rfl
  | arr u v l r => rw [splice,sem,sem,l h,r h]
  | all k u ih =>
    rw [splice,sem,sem]
    apply congrArg (B.forallR _)
    funext x; exact ih (h.operand _ _)
  | app k f u ih =>
    let v := splice j act (localCut j c k) (argOperand j a k) u
    have hv : arg (sem B v) Δ k = arg (sem B u) Γ k := by
      cases k with
      | zero => exact ih h
      | succ k => funext x; exact ih (h.operand _ _)
    by_cases e : j = k+1
    · subst j
      simp only [splice,ite_true,sem,h.main f]
      by_cases fz : c = f
      · rw [ite_eq_left fz,ite_eq_left fz,ha k rfl,hb k,← hv]; rfl
      · rw [ite_eq_right fz,ite_eq_right fz,sem,← hv]
    · simp only [splice,ite_eq_right e,sem,h.side (k+1) e]
      rw [← hv]

theorem semInst (hb : Strict B) (j : Nat) (a u : Ty) (Γ : Dict A) :
    sem B (inst j 0 a u) Γ = sem B u (push Γ j (arg (sem B a) Γ j)) := by
  induction j generalizing a u Γ with
  | zero =>
    rw [inst]
    exact semSplice hb (fun k h => by contradiction) (place Γ 0 _) u
  | succ j ih =>
    rw [inst]
    exact semSplice hb (fun k e => by
      have eq : j = k := Nat.succ.inj e
      subst k; exact fun p v Δ => ih v p Δ) (place Γ (j+1) _) u

namespace Capture4

-- In the ambient context take X:K₀ and F:K₁. The new head G:K₂
-- specializes to λV.V(F X). Enter newer Y:K₀ and W:K₁ first.
def a := Ty.app 0 0 (.app 0 1 (.var 0))
def older := Ty.app 0 1 (.var 1)
def v := Ty.arr (.var 0) (.app 0 1 (.var 2))
def u := Ty.all 0 (.all 1 (.app 1 0 v))
def rhs := Ty.all 0 (.all 1 (.arr older older))

theorem capture : inst 2 0 a u = rhs := rfl

def stale := Ty.app 0 0 (.var 0)

theorem rejectStale :
    inst 2 0 a u ≠ Ty.all 0 (.all 1 (.arr stale older)) ∧
    inst 2 0 a u ≠ Ty.all 0 (.all 1 (.arr older stale)) := by
  rw [capture]
  decide

end Capture4

end Aperture.Tier
