import GradedClocks.Internal.ApertureOracleModel

namespace Aperture.Pure.Oracle
open Syntax (Proper)
variable {x y : Data} {P Q : SetV} {α : Types} {β : Ops} {ρ : Env}
  {Γ : List Proper} {m : E} {a : Proper} {j : Job}

theorem decompose {t k} (h : Has y (join t k)) : ∃ x, Has x t ∧ Has y (k x) := by
  induction t with
  | leaf x => exact ⟨x,.here,h⟩
  | read i f ih =>
    cases h with
    | @next _ _ n g =>
      obtain ⟨x,hx,hy⟩ := ih n g
      exact ⟨x,.next hx,hy⟩

theorem Total.chain {l : Job} {f : Data → Job} (d : Total j P)
    (body : ∀ x, P x → Total (f x) Q)
    (rule : ∀ {t k}, Eval j t → (∀ x, Has x t → Eval (f x) (k x)) → Eval l (join t k)) :
    Total l Q := by
  classical
  obtain ⟨t,h,ok⟩ := d
  have branches : ∀ x, ∃ u, Has x t → Eval (f x) u ∧ ∀ y, Has y u → Q y := by
    intro x
    by_cases e : Has x t
    · obtain ⟨u,hu,g⟩ := body x (ok x e)
      exact ⟨u,fun _ => ⟨hu,g⟩⟩
    · exact ⟨.leaf x,fun hx => False.elim (e hx)⟩
  let k := fun x => Classical.choose (branches x)
  have hk := fun x => Classical.choose_spec (branches x)
  refine ⟨join t k,rule h (fun x e => (hk x e).1),?_⟩
  intro y hy
  obtain ⟨x,hx,g⟩ := decompose hy
  exact (hk x hx).2 y g

theorem Total.leaf (h : Eval j (.leaf x)) (e : P x) : Total j P :=
  ⟨_,h,fun _ g => by cases g; exact e⟩

theorem Total.map {l R} (d : Total j P) (rule : ∀ {t}, Eval j t → Eval l t)
    (inc : ∀ v, P v → R v) : Total l R := by
  obtain ⟨t,g,h⟩ := d
  exact ⟨t,rule g,fun v e => inc v (h v e)⟩

theorem iterTotal {z h} (hz : sem α β a z)
    (hh : sem α β (.arr .ground (.arr a a)) h) (n : Nat) :
    Total (.iter z h n) (sem α β a) := by
  induction n with
  | zero => exact Total.leaf .base hz
  | succ i ih =>
    apply ih.chain (f := .advance h i) _ Eval.step
    intro x hx
    have g := hh (.num i) ⟨i,rfl⟩
    exact g.chain (f := fun y => .invoke y x) (fun _ e => e x hx) Eval.advance

def Matches (α : Types) (β : Ops) (Γ : List Proper) (ρ : Env) :=
  ∀ {i : Nat} {a}, Γ[i]? = some a → sem α β a (ρ i)

theorem Matches.add (h : Matches α β Γ ρ) (e : sem α β a x) :
    Matches α β (a::Γ) (extend x ρ) := by
  intro i b g
  cases i with
  | zero =>
    have eq : a = b := Option.some.inj g
    subst b; exact e
  | succ i => exact h (i := i) g

theorem Matches.weak (h : Matches α β Γ ρ) {γ δ p o}
    (hp : Weak 0 p α γ) (ho : Weak 0 o β δ) :
    Matches γ δ (Γ.map (Syntax.weaken p o 0 0)) ρ := by
  intro i a g
  rw [List.getElem?_map] at g
  cases e : Γ[i]? with
  | none => simp [e] at g
  | some b =>
    rw [e] at g
    have eq : Syntax.weaken p o 0 0 b = a := Option.some.inj g
    rw [← eq,semWeak hp ho]
    exact h e

def atomic (ρ : Env) : E → Data
  | .ret i => ρ i
  | .lam b => .clos b ρ
  | _ => .num 0

theorem valueEval (v : IsValue m) (ρ) : Eval (.run m ρ) (.leaf (atomic ρ m)) := by
  cases m <;> first | exact .ret | exact .lam | exact .zero | contradiction

theorem valueTotal (v : IsValue m) (d : Total (.run m ρ) P) : P (atomic ρ m) := by
  obtain ⟨t,h,g⟩ := d
  cases h <;> first | exact g _ .here | contradiction

theorem Check.total (d : Check Γ m a) (h : Matches α β Γ ρ) :
    Total (.run m ρ) (sem α β a) := by
  induction d generalizing α β ρ with
  | ret e => exact Total.leaf .ret (h e)
  | lam _ ih =>
    apply Total.leaf .lam
    intro x hx
    exact (ih (h.add hx)).map Eval.beta (fun _ e => e)
  | zero => exact Total.leaf .zero ⟨0,rfl⟩
  | succ e =>
    obtain ⟨n,g⟩ := h e
    exact Total.leaf (.succ g) ⟨n+1,rfl⟩
  | call f x => exact (h f _ (h x)).map Eval.call (fun _ e => e)
  | @bind _ _ b _ _ _ _ ih jh =>
    exact (ih h).chain (f := fun x => .run b (extend x ρ))
      (fun _ hx => jh (h.add hx)) Eval.bind
  | recN z f i =>
    obtain ⟨n,e⟩ := h i
    exact (iterTotal (h z) (h f) n).map (Eval.recN e) (fun _ g => g)
  | @gen _ op _ _ v _ ih =>
    apply Total.leaf (valueEval v _)
    cases op
    · intro A
      exact valueTotal v (ih (α := extend A α) (β := β)
        (h.weak (p := 1) (o := 0) (fun i => by simp [Syntax.shift,extend])
          (fun i => by simp [Syntax.shift])))
    · intro F
      exact valueTotal v (ih (α := α) (β := extend F β)
        (h.weak (p := 0) (o := 1) (fun i => by simp [Syntax.shift])
          (fun i => by simp [Syntax.shift,extend])))
  | spec x _ _ ih => exact (ih h).map (fun e => e) (fun _ e => specialize x e)

end Aperture.Pure.Oracle
