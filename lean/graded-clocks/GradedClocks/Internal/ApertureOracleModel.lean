import GradedClocks.Internal.ApertureOracleCompile

/-! External value predicates for the oracle witness language. An arrow
requires a complete dialogue on each admissible argument. -/
namespace Aperture.Pure.Oracle
open Syntax (Proper Argument normalize lower)

abbrev SetV := Data → Prop
abbrev Types := Nat → SetV
abbrev Ops := Nat → SetV → SetV

def numbers (x : Data) := ∃ n, x = .num n
def Total (j : Job) (P : SetV) := ∃ t, Eval j t ∧ ∀ x, Has x t → P x

def sem (α : Types) (β : Ops) : Proper → SetV
  | .ground => numbers
  | .var i => α i
  | .app f v => β f (sem α β v)
  | .arr a b => fun g => ∀ x, sem α β a x → Total (.invoke g x) (sem α β b)
  | .all false b => fun v => ∀ P, sem (extend P α) β b v
  | .all true b => fun v => ∀ F, sem α (extend F β) b v

def Weak {A : Type} (c p : Nat) (α δ : Nat → A) :=
  ∀ i, δ (Syntax.shift c p i) = α i

theorem Weak.lift {A c p} {α δ : Nat → A} (h : Weak c p α δ) (v : A) :
    Weak (c+1) p (extend v α) (extend v δ) := by
  intro i
  cases i with
  | zero => simp [Syntax.shift,extend]
  | succ i =>
    have e : Syntax.shift (c+1) p (i+1) = Syntax.shift c p i + 1 := by
      unfold Syntax.shift; split <;> split <;> omega
    rw [e]; exact h i

theorem semWeak {α β γ δ c d p o} (hp : Weak c p α γ) (ho : Weak d o β δ) (u) :
    sem γ δ (Syntax.weaken p o c d u) = sem α β u := by
  induction u generalizing α β γ δ c d with
  | ground => rfl
  | var i => exact hp i
  | app f v ih => rw [Syntax.weaken,sem,ho f,ih hp ho,sem]
  | arr a b i j => rw [Syntax.weaken,sem,sem,i hp ho,j hp ho]
  | all b u ih =>
    cases b <;> rw [Syntax.weaken,sem,sem] <;> funext v <;> apply propext <;> apply forall_congr'
    · intro P; rw [ih (hp.lift P) ho]
    · intro F; rw [ih hp (ho.lift F)]

def Tail {A : Type} (p : Nat) (α γ : Nat → A) := ∀ i, γ (i+p) = α i

theorem Tail.lift {A p} {α γ : Nat → A} (h : Tail p α γ) (x : A) :
    Tail (p+1) α (extend x γ) := fun i => h i

theorem Tail.weak {A p} {α γ : Nat → A} (h : Tail p α γ) : Weak 0 p α γ :=
  fun i => by simpa [Syntax.shift] using h i

theorem Tail.param {A p} {α γ : Nat → A} (h : Tail p α γ) (x : A) :
    Weak 1 p (extend x α) (extend x γ) := h.weak.lift x

def Place {A : Type} (p : Nat) (x : A) (α γ : Nat → A) :=
  ∀ i, α i = if p = i then x else γ (lower p i)

theorem Place.lift {A p x} {α γ : Nat → A} (h : Place p x α γ) (v : A) :
    Place (p+1) x (extend v α) (extend v γ) := by
  intro i
  cases i with
  | zero => simp [lower,extend]
  | succ i =>
    rw [show lower (p+1) (i+1) = lower p i + 1 by unfold lower; split <;> split <;> omega]
    simp only [extend,Nat.succ.injEq]
    exact h i

theorem placed {A : Type} (x : A) (γ : Nat → A) : Place 0 x (extend x γ) γ := by
  intro i; cases i <;> simp [lower,extend]

theorem semInsert {x p o α β γ δ μ} (hp : Tail p α γ) (ho : Tail o β δ)
    (h : Place p (sem α β x) μ γ) (u) :
    sem γ δ (Syntax.insert x p o u) = sem μ δ u := by
  induction u generalizing γ δ μ p o with
  | ground => rfl
  | var i =>
    rw [Syntax.insert,sem,h i]
    split
    · exact semWeak hp.weak ho.weak _
    · rfl
  | app f v ih => rw [Syntax.insert,sem,sem,ih hp ho h]
  | arr a b i j => rw [Syntax.insert,sem,sem,i hp ho h,j hp ho h]
  | all b u ih =>
    cases b <;> rw [Syntax.insert,sem,sem] <;> funext v <;> apply propext <;> apply forall_congr'
    · intro P; rw [ih (hp.lift P) ho (h.lift P)]
    · intro F; rw [ih hp (ho.lift F) h]

theorem semGraft (α β x u) :
    sem α β (Syntax.insert x 0 0 u) = sem (extend (sem α β x) α) β u :=
  semInsert (fun _ => rfl) (fun _ => rfl) (placed _ _) u

theorem semInst {a p o α β γ δ μ} (hp : Tail p α γ) (ho : Tail o β δ)
    (h : Place o (fun P => sem (extend P α) β a) μ δ) (u) :
    sem γ δ (Syntax.instantiate a p o u) = sem γ μ u := by
  induction u generalizing γ δ μ p o with
  | ground | var => rfl
  | app f v ih =>
    rw [Syntax.instantiate,sem,h f]
    split
    · rw [semGraft,semWeak (hp.param _) ho.weak,ih hp ho h]
    · rw [sem,ih hp ho h]
  | arr a b i j => rw [Syntax.instantiate,sem,sem,i hp ho h,j hp ho h]
  | all b u ih =>
    cases b <;> rw [Syntax.instantiate,sem,sem] <;> funext v <;> apply propext <;> apply forall_congr'
    · intro P; rw [ih (hp.lift P) ho h]
    · intro F; rw [ih hp (ho.lift F) (h.lift F)]

theorem specialize {α β u v} (x : Argument) (h : sem α β (.all x.operator u) v) :
    sem α β (normalize x u) v := by
  unfold normalize
  cases e : x.operator
  · rw [e] at h
    simp only [Bool.false_eq_true,↓reduceIte,semGraft]
    exact h _
  · rw [e] at h
    simp only [↓reduceIte]
    rw [semInst (α := α) (β := β) (fun _ => rfl) (fun _ => rfl) (placed _ _)]
    exact h _

end Aperture.Pure.Oracle
