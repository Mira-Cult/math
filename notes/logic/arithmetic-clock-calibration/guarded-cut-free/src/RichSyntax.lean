import Init
/-! A finitary signed predicate calculus. Expressions use a single de Bruijn
stack for bound variables and named free parameters. Arguments supplied
to opening are closed apart from free parameters. -/
namespace RichGentzen

inductive E where
  | slot (j : Nat)
  | p (s j : Nat)
  | zero
  | succ (x : E)
  | add (x y : E)
  | mul (x y : E)
  | abs (s : Nat) (a : E)
  | bot
  | eq (x y : E)
  | ap (x y : E)
  | neg (a : E)
  | conj (a b : E)
  | all (s : Nat) (a : E)
  deriving DecidableEq, Repr

namespace E

def arr (a b : E) : E := .neg (.conj a (.neg b))
def iff (a b : E) : E := .conj (arr a b) (arr b a)
def ex (s : Nat) (a : E) : E := .neg (.all s (.neg a))
def disj (a b : E) : E := .neg (.conj (.neg a) (.neg b))

/-- Strict upper bound on all free parameter indices. -/
def roof : E → Nat
  | .p _ i => i+1
  | .slot _ | .zero | .bot => 0
  | .succ a | .abs _ a | .neg a | .all _ a => a.roof
  | .add a b | .mul a b | .eq a b | .ap a b | .conj a b => max a.roof b.roof

/-- Instantiate the visible binder; outside variables in the result must be
parameters, not escaping slots. See the separate closing identity. -/
def plug (t : E) (d : Nat) : E → E
  | .slot j => if j = d then t else .slot j
  | .p s j => .p s j
  | .zero => .zero
  | .succ x => .succ (plug t d x)
  | .add x y => .add (plug t d x) (plug t d y)
  | .mul x y => .mul (plug t d x) (plug t d y)
  | .abs s a => .abs s (plug t (d+1) a)
  | .bot => .bot
  | .eq x y => .eq (plug t d x) (plug t d y)
  | .ap x y => .ap (plug t d x) (plug t d y)
  | .neg a => .neg (plug t d a)
  | .conj a b => .conj (plug t d a) (plug t d b)
  | .all s a => .all s (plug t (d+1) a)

def close (σ : Nat → E) (d : Nat) : E → E
  | .slot j => if j < d then .slot j else σ (j-d)
  | .p s j => .p s j
  | .zero => .zero
  | .succ x => .succ (close σ d x)
  | .add x y => .add (close σ d x) (close σ d y)
  | .mul x y => .mul (close σ d x) (close σ d y)
  | .abs s a => .abs s (close σ (d+1) a)
  | .bot => .bot
  | .eq x y => .eq (close σ d x) (close σ d y)
  | .ap x y => .ap (close σ d x) (close σ d y)
  | .neg a => .neg (close σ d a)
  | .conj a b => .conj (close σ d a) (close σ d b)
  | .all s a => .all s (close σ (d+1) a)

def cons (t : E) (σ : Nat → E) : Nat → E
  | 0 => t
  | j+1 => σ j
end E

inductive Kind where
  | obj (s : Nat)
  | fm
  deriving DecidableEq, Repr

inductive OK (k : Nat) : List Nat → E → Kind → Prop where
  | slot {Γ j s} : Γ[j]? = some s → s < k → OK k Γ (.slot j) (.obj s)
  | p {Γ j s} : s < k → OK k Γ (.p s j) (.obj s)
  | zero {Γ} : 0 < k → OK k Γ .zero (.obj 0)
  | succ {Γ x} : OK k Γ x (.obj 0) → OK k Γ (.succ x) (.obj 0)
  | add {Γ x y} : OK k Γ x (.obj 0) → OK k Γ y (.obj 0) → OK k Γ (.add x y) (.obj 0)
  | mul {Γ x y} : OK k Γ x (.obj 0) → OK k Γ y (.obj 0) → OK k Γ (.mul x y) (.obj 0)
  | abs {Γ s a} : s+1 < k → OK k (s::Γ) a .fm → OK k Γ (.abs s a) (.obj (s+1))
  | bot {Γ} : OK k Γ .bot .fm
  | eq {Γ x y} : OK k Γ x (.obj 0) → OK k Γ y (.obj 0) → OK k Γ (.eq x y) .fm
  | ap {Γ s x y} : OK k Γ x (.obj (s+1)) → OK k Γ y (.obj s) → OK k Γ (.ap x y) .fm
  | neg {Γ a} : OK k Γ a .fm → OK k Γ (.neg a) .fm
  | conj {Γ a b} : OK k Γ a .fm → OK k Γ b .fm → OK k Γ (.conj a b) .fm
  | all {Γ s a} : s < k → OK k (s::Γ) a .fm → OK k Γ (.all s a) .fm

variable {k : Nat} {t : E} {K : Kind} {Γ : List Nat}

theorem OK.plug_inert (h : OK k Γ t K) (w : E) (d : Nat) (hd : Γ.length ≤ d) :
    E.plug w d t = t := by
  induction h generalizing d with
  | @slot Γ j s g _ =>
    have u := (List.getElem?_eq_some_iff.mp g).choose
    simp [E.plug, show j ≠ d by omega]
  | p | zero | bot => rfl
  | succ _ ih | neg _ ih => simp [E.plug, ih d hd]
  | abs _ _ ih | all _ _ ih => simp [E.plug, ih _ (Nat.succ_le_succ hd)]
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh | conj _ _ ih jh =>
    simp [E.plug, ih d hd, jh d hd]

theorem OK.extend (h : OK k Γ t K) (Δ : List Nat) : OK k (Γ ++ Δ) t K := by
  induction h with
  | slot g hk =>
    refine .slot ?_ hk
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp g).choose, g]
  | p hk => exact .p hk
  | zero hk => exact .zero hk
  | succ _ ih => exact .succ ih
  | add _ _ ih jh => exact .add ih jh
  | mul _ _ ih jh => exact .mul ih jh
  | abs hs _ ih => exact .abs hs ih
  | bot => exact .bot
  | eq _ _ ih jh => exact .eq ih jh
  | ap _ _ ih jh => exact .ap ih jh
  | neg _ ih => exact .neg ih
  | conj _ _ ih jh => exact .conj ih jh
  | all hs _ ih => exact .all hs ih

/-- Commutation of the fresh one-step opening with simultaneous capture
closure. Substituted values are ground; no formula-size inequality is used. -/
theorem E.beta_close (σ : Nat → E) (hσ : ∀ j w d, E.plug w d (σ j) = σ j)
    (d : Nat) (w a : E) :
    E.plug w d (E.close σ (d+1) a) = E.close (E.cons w σ) d a := by
  induction a generalizing d with
  | slot j =>
    simp only [E.close]
    by_cases u : j < d
    · simp [u, show j < d+1 by omega, E.plug, show j ≠ d by omega]
    by_cases v : j = d
    · subst j; simp [E.plug, E.cons]
    simp only [show ¬ j < d+1 by omega, u, ↓reduceIte, hσ, show j-d = (j-(d+1))+1 by omega]
    rfl
  | p | zero | bot => rfl
  | succ _ ih | neg _ ih | abs _ _ ih | all _ _ ih => simp [E.close, E.plug, ih]
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh | conj _ _ ih jh =>
    simp [E.close, E.plug, ih, jh]

theorem OK.close_aux (h : OK k Γ t K) (B Δ : List Nat) (e : Γ = B ++ Δ) (σ : Nat → E)
    (hσ : ∀ j s, Δ[j]? = some s → OK k [] (σ j) (.obj s)) :
    OK k B (E.close σ B.length t) K := by
  induction h generalizing B with
  | @slot Γ j s g hk =>
    subst Γ
    simp only [E.close]
    split
    · rename_i hj
      exact .slot (by rwa [List.getElem?_append_left hj] at g) hk
    · rename_i hj
      rw [List.getElem?_append_right (Nat.le_of_not_lt hj)] at g
      exact (hσ _ _ g).extend B
  | p hk => exact .p hk
  | zero hk => exact .zero hk
  | succ _ ih => exact .succ (ih B e)
  | add _ _ ih jh => exact .add (ih B e) (jh B e)
  | mul _ _ ih jh => exact .mul (ih B e) (jh B e)
  | abs hs _ ih => exact .abs hs (ih (_::B) (by rw [e]; rfl))
  | bot => exact .bot
  | eq _ _ ih jh => exact .eq (ih B e) (jh B e)
  | ap _ _ ih jh => exact .ap (ih B e) (jh B e)
  | neg _ ih => exact .neg (ih B e)
  | conj _ _ ih jh => exact .conj (ih B e) (jh B e)
  | all hs _ ih => exact .all hs (ih (_::B) (by rw [e]; rfl))
end RichGentzen
