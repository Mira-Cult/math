import PALogic.Spec
/-! One new predicate symbol, no free set variables and no new logical rules. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary
inductive Form where
  | eq  : Term → Term → Form
  | lt  : Term → Term → Form
  | probe : Term → Form
  | imp : Form → Form → Form
  | neg : Form → Form
  | all : Nat → Form → Form
  deriving DecidableEq, Repr

def Form.bot : Form := .neg (.eq .zero .zero)
def Form.top : Form := .eq .zero .zero
def Form.or  (p q : Form) : Form := .imp (.neg p) q
def Form.and (p q : Form) : Form := .neg (.imp p (.neg q))
def Form.iff (p q : Form) : Form := .and (.imp p q) (.imp q p)
def Form.ex  (x : Nat) (p : Form) : Form := .neg (.all x (.neg p))
def Form.le  (t u : Term) : Form := .lt t (.succ u)
def Form.bAll (x : Nat) (bound : Term) (p : Form) : Form :=
  .all x (.imp (.lt (.var x) bound) p)
def Form.bEx (x : Nat) (bound : Term) (p : Form) : Form :=
  .ex x (.and (.lt (.var x) bound) p)

def Form.freeVars : Form → List Nat
  | .eq t u  => t.vars ++ u.vars
  | .lt t u  => t.vars ++ u.vars
  | .probe t => t.vars
  | .imp p q => p.freeVars ++ q.freeVars
  | .neg p   => p.freeVars
  | .all x p => p.freeVars.filter (fun v => v != x)

def SafeSubst (x : Nat) (s : Term) : Form → Prop
  | .eq _ _  => True
  | .lt _ _  => True
  | .probe _ => True
  | .imp p q => SafeSubst x s p ∧ SafeSubst x s q
  | .neg p   => SafeSubst x s p
  | .all y p => y = x ∨ (y ∉ s.vars ∧ SafeSubst x s p)

def Form.subst (p : Form) (x : Nat) (s : Term) : Form :=
  match p with
  | .eq t u  => .eq (t.subst x s) (u.subst x s)
  | .lt t u  => .lt (t.subst x s) (u.subst x s)
  | .probe t => .probe (t.subst x s)
  | .imp p q => .imp (p.subst x s) (q.subst x s)
  | .neg p   => .neg (p.subst x s)
  | .all y p => if y = x then .all y p else .all y (p.subst x s)

def inductionAx (x : Nat) (p : Form) : Form :=
  .imp (p.subst x .zero)
    (.imp (.all x (.imp p (p.subst x (.succ (.var x))))) (.all x p))

/-- The same Hilbert rules, in the language with one additional unary predicate. -/
inductive Derives : Form → Prop
  | mp   {p q : Form} : Derives (.imp p q) → Derives p → Derives q
  | gen  (x : Nat) {p : Form} : Derives p → Derives (.all x p)
  | k1   (p q : Form) : Derives (.imp p (.imp q p))
  | k2   (p q r : Form) :
      Derives (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)))
  | k3   (p q : Form) :
      Derives (.imp (.imp (.neg q) (.neg p)) (.imp p q))
  | allDist (x : Nat) (p q : Form) :
      Derives (.imp (.all x (.imp p q)) (.imp (.all x p) (.all x q)))
  | allVacuous (x : Nat) (p : Form) (hx : x ∉ p.freeVars) :
      Derives (.imp p (.all x p))
  | allElim (x : Nat) (t : Term) (p : Form) (h : SafeSubst x t p) :
      Derives (.imp (.all x p) (p.subst x t))
  | eqRefl (t : Term) : Derives (.eq t t)
  | eqSubst (x : Nat) (t u : Term) (p : Form)
      (ht : SafeSubst x t p) (hu : SafeSubst x u p) :
      Derives (.imp (.eq t u) (.imp (p.subst x t) (p.subst x u)))
  | pa1 (t : Term) : Derives (.neg (.eq (.succ t) .zero))
  | pa2 (t u : Term) : Derives (.imp (.eq (.succ t) (.succ u)) (.eq t u))
  | pa3 (t : Term) : Derives (.eq (.add t .zero) t)
  | pa4 (t u : Term) : Derives (.eq (.add t (.succ u)) (.succ (.add t u)))
  | pa5 (t : Term) : Derives (.eq (.mul t .zero) .zero)
  | pa6 (t u : Term) : Derives (.eq (.mul t (.succ u)) (.add (.mul t u) t))
  | ltZero (t : Term) : Derives (.neg (.lt t .zero))
  | ltSucc (t u : Term) :
      Derives (.iff (.lt t (.succ u)) (.or (.lt t u) (.eq t u)))
  | ind (x : Nat) (p : Form)
      (h0 : SafeSubst x .zero p) (hs : SafeSubst x (.succ (.var x)) p) :
      Derives (inductionAx x p)

def lift : PA.Form → Form
  | .eq t u => .eq t u
  | .lt t u => .lt t u
  | .imp a b => .imp (lift a) (lift b)
  | .neg a => .neg (lift a)
  | .all x a => .all x (lift a)

def forget : Form → PA.Form
  | .eq t u => .eq t u
  | .lt t u => .lt t u
  | .probe t => .eq t .zero
  | .imp a b => .imp (forget a) (forget b)
  | .neg a => .neg (forget a)
  | .all x a => .all x (forget a)

@[simp] theorem forget_lift (p : PA.Form) : forget (lift p) = p := by
  induction p <;> simp [lift,forget, *]

@[simp] theorem lift_free (p : PA.Form) : (lift p).freeVars = p.freeVars := by
  induction p <;> simp [lift,Form.freeVars,PA.Form.freeVars, *]

@[simp] theorem lift_safe (p : PA.Form) (x : Nat) (s : Term) :
    SafeSubst x s (lift p) ↔ PA.SafeSubst x s p := by
  induction p <;> simp [lift,SafeSubst,PA.SafeSubst, *]

@[simp] theorem lift_subst (p : PA.Form) (x : Nat) (s : Term) :
    lift (p.subst x s) = (lift p).subst x s := by
  induction p <;> simp [lift,Form.subst,PA.Form.subst, *]
  split <;> simp [lift, *]

theorem lift_proof {p : PA.Form} (h : PA.Derives p) : Derives (lift p) := by
  induction h with
  | mp _ _ u v => exact .mp u v
  | gen x _ u => exact .gen x u
  | k1 => exact .k1 _ _
  | k2 => exact .k2 _ _ _
  | k3 => exact .k3 _ _
  | allDist => exact .allDist _ _ _
  | allVacuous x p hx => exact .allVacuous _ _ (by simpa using hx)
  | allElim x t p ht =>
    simp only [lift,lift_subst]
    exact .allElim x t (lift p) (by simpa using ht)
  | eqRefl => exact .eqRefl _
  | eqSubst x t u p ht hu =>
    simp only [lift,lift_subst]
    exact .eqSubst x t u (lift p) (by simpa using ht) (by simpa using hu)
  | pa1 => exact .pa1 _
  | pa2 => exact .pa2 _ _
  | pa3 => exact .pa3 _
  | pa4 => exact .pa4 _ _
  | pa5 => exact .pa5 _
  | pa6 => exact .pa6 _ _
  | ltZero => exact .ltZero _
  | ltSucc => exact .ltSucc _ _
  | ind x p h0 hs =>
    simp only [PA.inductionAx,lift,lift_subst]
    exact .ind x (lift p) (by simpa using h0) (by simpa using hs)

@[simp] theorem forget_free (p : Form) : (forget p).freeVars = p.freeVars := by
  induction p <;> simp [forget,Form.freeVars,PA.Form.freeVars,Term.vars, *]

@[simp] theorem forget_safe (p : Form) (x : Nat) (s : Term) :
    PA.SafeSubst x s (forget p) ↔ SafeSubst x s p := by
  induction p <;> simp [forget,SafeSubst,PA.SafeSubst, *]

@[simp] theorem forget_subst (p : Form) (x : Nat) (s : Term) :
    forget (p.subst x s) = (forget p).subst x s := by
  induction p <;> simp [forget,Form.subst,PA.Form.subst,Term.subst, *]
  split <;> simp [forget, *]

theorem forget_proof {p : Form} (h : Derives p) : PA.Derives (forget p) := by
  induction h with
  | mp _ _ u v => exact .mp u v
  | gen x _ u => exact .gen x u
  | k1 => exact .k1 _ _
  | k2 => exact .k2 _ _ _
  | k3 => exact .k3 _ _
  | allDist => exact .allDist _ _ _
  | allVacuous x p hx => exact .allVacuous _ _ (by simpa using hx)
  | allElim x t p ht =>
    simp only [forget,forget_subst]
    exact .allElim x t (forget p) (by simpa using ht)
  | eqRefl => exact .eqRefl _
  | eqSubst x t u p ht hu =>
    simp only [forget,forget_subst]
    exact .eqSubst x t u (forget p) (by simpa using ht) (by simpa using hu)
  | pa1 => exact .pa1 _
  | pa2 => exact .pa2 _ _
  | pa3 => exact .pa3 _
  | pa4 => exact .pa4 _ _
  | pa5 => exact .pa5 _
  | pa6 => exact .pa6 _ _
  | ltZero => exact .ltZero _
  | ltSucc => exact .ltSucc _ _
  | ind x p h0 hs =>
    simp only [inductionAx,forget,forget_subst]
    exact .ind x (forget p) (by simpa using h0) (by simpa using hs)

theorem conservative (p : PA.Form) : Derives (lift p) ↔ PA.Derives p :=
  ⟨fun h => by simpa using forget_proof h, lift_proof⟩

theorem safeBoth (x : Nat) (p : Form) :
    SafeSubst x .zero p ∧ SafeSubst x (.succ (.var x)) p := by
  induction p <;> simp [SafeSubst,Term.vars, *]
  all_goals grind

theorem fullInd (x : Nat) (p : Form) : Derives (inductionAx x p) :=
  .ind x p (safeBoth x p).1 (safeBoth x p).2

def TI (e : PA.Form) : Form :=
  let p (x : Nat) := Form.probe (.var x)
  .imp (.all 1 (.imp (.all 0 (.imp (lift e) (p 0))) (p 1))) (.all 1 (p 1))

end PALogic.Spec.PA.Unary

set_option autoImplicit false
namespace PALogic.Spec.PA.Unary

theorem termSub (ρ : Env) (t : Term) (x : Nat) (u : Term) :
    (t.subst x u).eval ρ = t.eval (ρ.update x (u.eval ρ)) := by
  induction t <;> simp [Term.subst,Term.eval, *]
  split <;> simp [Term.eval,Env.update, *]

theorem agreeTerm (ρ σ : Env) (t : Term)
    (same : ∀ i ∈ t.vars, ρ i = σ i) : t.eval ρ = t.eval σ := by
  induction t with
  | zero => rfl
  | var v => exact same _ (List.mem_singleton_self _)
  | succ t ih => exact congrArg Nat.succ (ih same)
  | add t u ih jh | mul t u ih jh =>
    simp only [Term.eval,ih (fun i h => same i (List.mem_append_left _ h)),
      jh (fun i h => same i (List.mem_append_right _ h))]

inductive Atom where
  | fact : Bool → Atom
  | cell : Nat → Nat → Atom
  | drop : Nat → Atom

inductive G where
  | lit : Bool → Atom → G
  | pair : Bool → G → G → G
  | quant : Bool → (Nat → G) → G

def G.rev : G → G
  | .lit b a => .lit (!b) a
  | .pair b p q => .pair (!b) p.rev q.rev
  | .quant b f => .quant (!b) (fun n => (f n).rev)

@[simp] theorem G.flip (p : G) : p.rev.rev = p := by
  induction p with
  | lit | pair => simp [rev, *]
  | quant b f ih => simp [rev,ih]


def range (n : Nat) := G.quant true (fun i => .lit false (.cell i n))

def ground (ρ : Env) : Form → G
  | .eq t u => .lit true (.fact (decide (t.eval ρ = u.eval ρ)))
  | .lt t u => .lit true (.fact (decide (t.eval ρ < u.eval ρ)))
  | .probe t => range (t.eval ρ)
  | .neg p => (ground ρ p).rev
  | .imp p q => .pair false (ground ρ p).rev (ground ρ q)
  | .all x p => .quant true (fun n => ground (ρ.update x n) p)

theorem agree (p : Form) (ρ σ : Env) (same : ∀ i ∈ p.freeVars, ρ i = σ i) :
    ground ρ p = ground σ p := by
  induction p generalizing ρ σ with
  | eq t u | lt t u =>
    simp only [ground,agreeTerm ρ σ t (fun i h => same i (List.mem_append_left _ h)),
      agreeTerm ρ σ u (fun i h => same i (List.mem_append_right _ h))]
  | probe t => rw [ground,ground,agreeTerm ρ σ t same]
  | neg a ih => exact congrArg G.rev (ih _ _ same)
  | imp p q ih jh =>
    simp only [ground,ih ρ σ (fun i h => same i (List.mem_append_left _ h)),
      jh ρ σ (fun i h => same i (List.mem_append_right _ h))]
  | all x p ih =>
    apply congrArg (G.quant true)
    funext n
    apply ih
    intro i hi
    by_cases a : i = x
    · simp [Env.update,a]
    · have b := same i (by simp [Form.freeVars,hi,a])
      simp [Env.update,a,b]

theorem atOwn (ρ : Env) (x n : Nat) : (ρ.update x n) x = n := by simp [Env.update]

theorem reset (ρ : Env) (x m n : Nat) :
    (ρ.update x m).update x n = ρ.update x n := by
  funext i
  by_cases h : i=x <;> simp [Env.update,h]

theorem opened (p : Form) (x : Nat) (u : Term) (h : SafeSubst x u p) (ρ : Env) :
    ground ρ (p.subst x u) = ground (ρ.update x (u.eval ρ)) p := by
  induction p generalizing ρ with
  | eq | lt | probe => simp [Form.subst,ground,termSub]
  | imp p q ih jh => simp [Form.subst,ground,ih h.1,jh h.2]
  | neg p ih => simp [Form.subst,ground,ih h]
  | all y p ih =>
    rw [Form.subst]
    split
    · rename_i a
      simp [ground,a,reset]
    · rename_i a
      have b := h.resolve_left a
      simp only [ground,ih b.2]
      apply congrArg (G.quant true)
      funext n
      have c : u.eval (ρ.update y n) = u.eval ρ := by
        apply agreeTerm
        intro i hi
        have : i ≠ y := fun e => b.1 (e ▸ hi)
        simp [Env.update,this]
      rw [c]
      suffices (ρ.update y n).update x (u.eval ρ) = (ρ.update x (u.eval ρ)).update y n by
        rw [this]
      funext i
      by_cases f : i=y
      · simp [Env.update,f,a]
      · simp [Env.update,f]

inductive Fits : G → Nat → Prop
  | literal (a t n) : Fits (.lit a t) n
  | binary {p q n} (b) : Fits p n → Fits q n → Fits (.pair b p q) (n+1)
  | bind {f : Nat → G} {n} (b) : (∀ i, Fits (f i) n) → Fits (.quant b f) (n+1)

theorem Fits.more {a : G} {m n : Nat} (e : Fits a m) (h : m ≤ n) : Fits a n := by
  induction e generalizing n with
  | literal => exact .literal _ _ _
  | binary b _ _ ih jh =>
    cases n with
    | zero => omega
    | succ n => exact .binary b (ih (by omega)) (jh (by omega))
  | bind b _ ih =>
    cases n with
    | zero => omega
    | succ n => exact .bind b (fun i => ih i (by omega))

theorem Fits.flip {a : G} {m : Nat} (e : Fits a m) : Fits a.rev m := by
  induction e with
  | literal => exact .literal _ _ _
  | binary b _ _ ih jh => exact .binary (!b) ih jh
  | bind b _ ih => exact .bind (!b) ih

def cost : Form → Nat
  | .eq .. | .lt .. => 0
  | .probe .. => 1
  | .neg p => cost p
  | .imp p q => max (cost p) (cost q) + 1
  | .all _ p => cost p + 1

theorem bound (p : Form) (ρ : Env) : Fits (ground ρ p) (cost p) := by
  induction p generalizing ρ with
  | eq | lt => exact .literal _ _ _
  | probe => exact .bind true (fun i => .literal _ _ _)
  | neg _ ih => exact (ih _).flip
  | imp a b ih jh =>
    exact .binary false ((ih ρ).flip.more (Nat.le_max_left _ _))
      ((jh ρ).more (Nat.le_max_right _ _))
  | all x p ih => exact .bind true (fun i => ih _)

end PALogic.Spec.PA.Unary

/-! A grounded, one-sided calculus. The height label (a,b) means ω*a+b.
The separate index c means that every cut has logical depth ≤ c.
Only one Read rule changes the consumed prefix. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary

abbrev Seq := List G
abbrev Edge := Nat → Nat → Bool

def known (E : Edge) (p : List Nat) (b : Bool) : Atom → Prop
  | .fact x => x = b
  | .cell i n => ∃ y, p[i]? = some y ∧ decide (y = n) = b
  | .drop i => ∃ x y, p[i]? = some x ∧ p[i+1]? = some y ∧ (!E y x) = b

inductive Raw (E : Edge) (c : Nat) : Nat → Nat → List Nat → Seq → Prop
  | close {a b p Γ s t} : G.lit s t ∈ Γ → known E p s t → Raw E c a b p Γ
  | read {a b p Γ} : (∀ i, Raw E c a b (p ++ [i]) Γ) → Raw E c a (b+1) p Γ
  | either {a b p Γ x y} : G.pair false x y ∈ Γ → Raw E c a b p (x::y::Γ) →
      Raw E c a (b+1) p Γ
  | both {a b p Γ x y} : G.pair true x y ∈ Γ → Raw E c a b p (x::Γ) →
      Raw E c a b p (y::Γ) → Raw E c a (b+1) p Γ
  | choose {a b p Γ f} : G.quant false f ∈ Γ → (i : Nat) → Raw E c a b p (f i::Γ) →
      Raw E c a (b+1) p Γ
  | every {a p Γ f} : G.quant true f ∈ Γ → (z : Nat → Nat) →
      (∀ i, Raw E c a (z i) p (f i::Γ)) → Raw E c (a+1) 0 p Γ
  | cut {a b p Γ x} : Fits x c → Raw E c a b p (x::Γ) → Raw E c a b p (x.rev::Γ) →
      Raw E c a (b+1) p Γ
  | copy {a b p Γ u v} : (a < u ∨ a = u ∧ b < v) → Raw E c a b p Γ → Raw E c u v p Γ

variable {E : Edge} {c a b : Nat} {p : List Nat} {Γ : Seq}

theorem Raw.raise {u v : Nat} (e : Raw E c a b p Γ)
    (h : a < u ∨ a = u ∧ b ≤ v) : Raw E c u v p Γ := by
  rcases h with h|⟨rfl,h⟩
  · exact .copy (.inl h) e
  rcases Nat.lt_or_eq_of_le h with h|rfl
  · exact .copy (.inr ⟨rfl,h⟩) e
  · exact e

theorem Raw.relax {u : Nat} (e : Raw E c a b p Γ) (h : c ≤ u) : Raw E u a b p Γ := by
  induction e with
  | close x y => exact .close x y
  | read _ ih => exact .read ih
  | either h _ ih => exact .either h ih
  | both h _ _ ih jh => exact .both h ih jh
  | choose h i _ ih => exact .choose h i ih
  | every h z _ ih => exact .every h z ih
  | cut f _ _ ih jh => exact .cut (f.more h) ih jh
  | copy s _ ih => exact .copy s ih

theorem Raw.weaken {Δ : Seq} (e : Raw E c a b p Γ) (h : Γ ⊆ Δ) : Raw E c a b p Δ := by
  induction e generalizing Δ with
  | close x y => exact .close (h x) y
  | read _ ih => exact .read (fun n => ih n h)
  | either z _ ih => exact .either (h z) (ih (List.cons_subset_cons _ (List.cons_subset_cons _ h)))
  | both z _ _ ih jh =>
    exact .both (h z) (ih (List.cons_subset_cons _ h)) (jh (List.cons_subset_cons _ h))
  | choose z i _ ih => exact .choose (h z) i (ih (List.cons_subset_cons _ h))
  | every z f _ ih => exact .every (h z) f (fun n => ih n (List.cons_subset_cons _ h))
  | cut f _ _ ih jh =>
    exact .cut f (ih (List.cons_subset_cons _ h)) (jh (List.cons_subset_cons _ h))
  | copy s _ ih => exact .copy s (ih h)

/-- Extra reads are real successive Read steps. The premise is stronger than
needed: no condition on the values of the old prefix is required here. -/
theorem reach (n : Nat)
    (f : ∀ q : List Nat, p.length+n ≤ q.length → Raw E c a b q Γ) :
    Raw E c a (b+n) p Γ := by
  induction n generalizing p with
  | zero => exact f p (Nat.le_refl _)
  | succ n ih =>
    apply Raw.read
    intro i
    apply ih
    intro q hq
    apply f
    simp only [List.length_append,List.length_cons,List.length_nil] at hq
    omega

theorem opposite {s t} (u : G.lit s t ∈ Γ) (v : G.lit (!s) t ∈ Γ) :
    Raw E c 1 0 p Γ := by
  have pick {q : List Nat} {b : Bool} (h : known E q b t) : Raw E c 0 0 q Γ := by
    cases s <;> cases b
    · exact .close u h
    · exact .close v h
    · exact .close v h
    · exact .close u h
  cases t with
  | fact x => exact Raw.copy (a:=0) (b:=0) (.inl (by decide)) (pick (b:=x) rfl)
  | cell i x =>
    apply Raw.copy (a:=0) (b:=0+(i+1)) (.inl (by decide))
    apply reach
    intro q h
    have ix : i < q.length := by omega
    exact pick (b:=decide (q[i] = x)) ⟨_,List.getElem?_eq_getElem ix,rfl⟩
  | drop i =>
    apply Raw.copy (a:=0) (b:=0+(i+2)) (.inl (by decide))
    apply reach
    intro q h
    have ix : i < q.length := by omega
    have iy : i+1 < q.length := by omega
    exact pick (b:=!(E q[i+1] q[i])) ⟨_,_,List.getElem?_eq_getElem ix,
      List.getElem?_eq_getElem iy,rfl⟩

theorem identity {x : G} {r} (f : Fits x r) (u : x ∈ Γ) (v : x.rev ∈ Γ) :
    Raw E c (r+1) 0 p Γ := by
  induction f generalizing Γ with
  | literal =>
    exact (opposite u v).raise (by omega)
  | @binary x y n flag fx fy ih jh =>
    apply Raw.copy (a:=n+1) (b:=2) (.inl (by omega))
    cases flag
    · apply Raw.either u
      have m : G.pair true x.rev y.rev ∈ x::y::Γ := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ v)
      apply Raw.both m
      · exact ih (by simp) (by simp)
      · exact jh (by simp) (by simp)
    · apply Raw.either (x:=x.rev) (y:=y.rev) v
      apply Raw.both (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ u))
      · exact ih (by simp) (by simp)
      · exact jh (by simp) (by simp)
  | @bind f n flag hf ih =>
    cases flag
    · apply Raw.every (f:=fun i => (f i).rev) v (fun _ => 1)
      intro i
      exact Raw.choose (List.mem_cons_of_mem _ u) i (ih i (by simp) (by simp))
    · apply Raw.every u (fun _ => 1)
      intro i
      exact Raw.choose (f:=fun i => (f i).rev) (List.mem_cons_of_mem _ v) i
        (ih i (by simp) (by simp))

/-- Uniform closure of a single number-induction inference. -/
theorem unroll (F : Nat → G) (fit : ∀ n, Fits (F n) c)
    (base : Raw E c a b p (F 0::Γ))
    (step : ∀ n, Raw E c a b p ((F n).rev :: F (n+1) :: Γ))
    (n : Nat) : Raw E c a (b+n) p (F n::Γ) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    apply Raw.cut (fit n)
    · apply ih.weaken
      intro u hu
      rcases List.mem_cons.mp hu with rfl|h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    · exact (step n).raise (.inr ⟨rfl,Nat.le_add_right b n⟩)

theorem indRule (F : Nat → G) (fit : ∀ n, Fits (F n) c)
    (principal : G.quant true F ∈ Γ)
    (base : Raw E c a b p (F 0::Γ))
    (step : ∀ n, Raw E c a b p ((F n).rev :: F (n+1) :: Γ)) :
    Raw E c (a+1) 0 p Γ :=
  .every principal (fun n => b+n) (unroll F fit base step)

end PALogic.Spec.PA.Unary

set_option autoImplicit false
namespace PALogic.Spec.PA.Unary

def scheme (F : Nat → G) : G :=
  .pair false (F 0).rev (.pair false
    (.quant false (fun n => .pair true (F n) (F (n+1)).rev))
    (.quant true F))

theorem schemeGround (ρ : Env) (x : Nat) (p : Form) :
    ground ρ (inductionAx x p) = scheme (fun n => ground (ρ.update x n) p) := by
  have b := safeBoth x p
  simp only [inductionAx,ground,opened p x _ b.1,opened p x _ b.2,Term.eval,
    G.rev, Bool.not_true, Bool.not_false,G.flip,reset,atOwn,scheme]

theorem generated (E : Edge) (p : List Nat) (c : Nat) (F : Nat → G)
    (fit : ∀ n, Fits (F n) c) {Γ : Seq} (h : scheme F ∈ Γ) :
    Raw E c (c+2) 2 p Γ := by
  let t := G.quant false (fun n => G.pair true (F n) (F (n+1)).rev)
  change G.pair false _ (G.pair false t _) ∈ Γ at h
  apply Raw.either h
  apply Raw.either (List.mem_cons_of_mem _ List.mem_cons_self)
  apply indRule (a:=c+1) (b:=2) F fit (by simp)
  · exact (identity (fit 0) (by simp) (by simp)).raise (by omega)
  intro n
  apply Raw.choose (f:=fun i => G.pair true (F i) (F (i+1)).rev)
    (show t ∈ _ from by simp) n
  apply Raw.both List.mem_cons_self
  · exact identity (fit n) (by simp) (by simp)
  · exact identity (fit (n+1)) (by simp) (by simp)

theorem inductionRank (E : Edge) (w : List Nat) (x : Nat) (p : Form) (ρ : Env)
    {Γ : Seq} (a : ground ρ (inductionAx x p) ∈ Γ) :
    Raw E (cost p) (cost p + 2) 2 w Γ := by
  rw [schemeGround] at a
  exact generated E w _ _ (fun _ => bound p _) a

end PALogic.Spec.PA.Unary
