import GradedClocks.Internal.ApertureHereditary

namespace Aperture.Factor
open Aperture.Pure
open Aperture.Pure.Oracle (Weak)
open Syntax (Proper)

theorem numeral (α β n) : sem α β N (church n) (church n) := by
  intro Y f g hf x y hx
  apply Y.left (.left .beta)
  apply Y.right (.left .beta)
  unfold plug
  simp only [sub,subPower]
  change Y (.app (.lam (power (Pure.shift f) (.var 0) n)) x)
    (.app (.lam (power (Pure.shift g) (.var 0) n)) y)
  apply Y.left .beta
  apply Y.right .beta
  unfold plug
  rw [subPower,subPower]
  change Y (power (plug (Pure.shift f) x) x n) (power (plug (Pure.shift g) y) y n)
  rw [dropShift,dropShift]
  induction n with
  | zero => exact hx
  | succ n ih => exact hf _ _ ih

theorem askIff {f g : T} (h : ∀ n, rigid (.app f (church n)) (.app g (church n))) :
    rigid (.q f) (.q g) := by
  intro t
  constructor
  · intro obs
    cases obs with
    | ask k => exact .ask (fun i => (h i _).mp (k i))
    | beta step => cases step
  · intro obs
    cases obs with
    | ask k => exact .ask (fun i => (h i _).mpr (k i))
    | beta step => cases step

def Related (α : Types) (β : Ops) (Γ : List Proper) (ρ σ : Pure.Env) :=
  ∀ {i : Nat} {a}, Γ[i]? = some a → sem α β a (ρ i) (σ i)

variable {α : Types} {β : Ops} {Γ : List Proper} {ρ σ : Pure.Env} {m : T} {a : Proper}

theorem Related.add {x y} (h : Related α β Γ ρ σ) (e : sem α β a x y) :
    Related α β (a::Γ) (extend x ρ) (extend y σ) := by
  intro i b g
  cases i with
  | zero =>
    have eq : a = b := Option.some.inj g
    subst b; exact e
  | succ i => exact h (i := i) g

theorem Related.weak (h : Related α β Γ ρ σ) {γ δ p o}
    (hp : Weak 0 p α γ) (ho : Weak 0 o β δ) :
    Related γ δ (Γ.map (Syntax.weaken p o 0 0)) ρ σ := by
  intro i b g
  rw [List.getElem?_map] at g
  cases e : Γ[i]? with
  | none => simp [e] at g
  | some u =>
    rw [e] at g
    have eq : Syntax.weaken p o 0 0 u = b := Option.some.inj g
    rw [← eq,semWeak hp ho]
    exact h e

theorem fundamental (d : Deriv Γ m a) (h : Related α β Γ ρ σ) :
    sem α β a (sub ρ m) (run σ (factor d)) := by
  induction d generalizing α β ρ σ with
  | var e => exact h e
  | @lam Γ b u v d ih =>
    intro x y e
    apply (sem α β v).left (contract ρ b x)
    apply (sem α β v).right (beta σ (factor d) y)
    exact ih (h.add e)
  | app _ _ i j => exact i h _ _ (j h)
  | z => exact fun _ => Iff.rfl
  | q _ ih => exact askIff (fun n => ih h _ _ (numeral α β n))
  | @gen _ op _ _ _ ih =>
    cases op
    · intro Y
      exact ih (α := extend Y α) (β := β)
        (h.weak (p := 1) (o := 0) (fun i => by simp [Syntax.shift,extend])
          (fun i => by simp [Syntax.shift]))
    · intro F
      exact ih (α := α) (β := extend F β)
        (h.weak (p := 0) (o := 1) (fun i => by simp [Syntax.shift])
          (fun i => by simp [Syntax.shift,extend]))
  | spec x _ ih => exact instanceOK x (ih h)

theorem exactTree (d : Deriv [] m .ground) (t : Tree Nat) :
    Sees m t ↔ Sees (label (factor d)) t := by
  have h := fundamental d (α := fun _ => rigid) (β := fun _ A => A)
    (ρ := T.var) (σ := T.var) (by intro i a e; simp at e)
  rw [run,subId,subId] at h
  exact h t

end Aperture.Factor
