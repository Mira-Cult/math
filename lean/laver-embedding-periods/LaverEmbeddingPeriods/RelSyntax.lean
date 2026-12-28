import LaverEmbeddingPeriods.SmallWitness

/-! A finite signature of binary predicates for structures closed under
ordered pairs. Every expression is first-order, by literal compilation. -/
set_option autoImplicit false
open LaverCopy.SetImage

namespace LaverCopy.Traces.Binary
universe u
variable {V : Type u} {m : Rel V} {d : V → V → V} {A B : V} {F : V → V}

def Paired (m : Rel V) (d : V → V → V) (A : V) :=
  ∀ x y, m x A → m y A → m (pair d x y) A

inductive Leaf where
  | mem | eq | fst | snd

inductive Op where
  | and | imp | swap | comp

inductive Expr where
  | base (a : Leaf)
  | node (op : Op) (l r : Expr)

def atom (m : Rel V) (d : V → V → V) (A : V) : Leaf → Rel V
  | .mem => m
  | .eq => Eq
  | .fst => fun x y => ∃ z, m z A ∧ x=pair d y z
  | .snd => fun x y => ∃ z, m z A ∧ x=pair d z y

def applyOp (m : Rel V) (A : V) (P Q : Rel V) : Op → Rel V
  | .and => fun x y => P x y ∧ Q x y
  | .imp => fun x y => P x y → Q x y
  | .swap => fun x y => P y x
  | .comp => fun x y => ∃ z, m z A ∧ P x z ∧ Q z y

def eval (m : Rel V) (d : V → V → V) (A : V) : Expr → Rel V
  | .base p => atom m d A p
  | .node op a b => applyOp m A (eval m d A a) (eval m d A b) op

def leafF : Leaf → Nat → Nat → Form
  | .mem, i, j => .mem i j
  | .eq, i, j => .eq i j
  | .fst, i, j => .ex (ordered (i+1) (j+1) 0)
  | .snd, i, j => .ex (ordered (i+1) 0 (j+1))

def emit : Expr → Nat → Nat → Form
  | .base p,i,j => leafF p i j
  | .node .and a b,i,j => .and (emit a i j) (emit b i j)
  | .node .imp a b,i,j => .imp (emit a i j) (emit b i j)
  | .node .swap a _,i,j => emit a j i
  | .node .comp a b,i,j => .ex (.and (emit a (i+1) 0) (emit b 0 (j+1)))

theorem leaf_code (ext : Ext m) (dbl : Double m d) (tr : Transitive m A)
    (σ : Nat → V) (i j : Nat) (xi : m (σ i) A) (yj : m (σ j) A) (a : Leaf) :
    Sat m A σ (leafF a i j) ↔ atom m d A a (σ i) (σ j) := by
  cases a with
  | mem | eq => rfl
  | fst =>
    change (∃ z, m z A ∧ Ordered m A (σ i) (σ j) z) ↔ _
    exact ⟨fun ⟨z,za,h⟩ => ⟨z,za,(abs_pair ext dbl tr xi yj za).mp h⟩,
      fun ⟨z,za,h⟩ => ⟨z,za,(abs_pair ext dbl tr xi yj za).mpr h⟩⟩
  | snd =>
    change (∃ z, m z A ∧ Ordered m A (σ i) z (σ j)) ↔ _
    exact ⟨fun ⟨z,za,h⟩ => ⟨z,za,(abs_pair ext dbl tr xi za yj).mp h⟩,
      fun ⟨z,za,h⟩ => ⟨z,za,(abs_pair ext dbl tr xi za yj).mpr h⟩⟩

theorem emit_code (ext : Ext m) (dbl : Double m d) (tr : Transitive m A)
    (σ : Nat → V) (i j : Nat) (xi : m (σ i) A) (yj : m (σ j) A) (e : Expr) :
    Sat m A σ (emit e i j) ↔ eval m d A e (σ i) (σ j) := by
  induction e generalizing σ i j with
  | base a => exact leaf_code ext dbl tr σ i j xi yj a
  | node op a b h k =>
    cases op with
    | and => exact and_congr (h _ _ _ xi yj) (k _ _ _ xi yj)
    | imp => exact imp_congr (h _ _ _ xi yj) (k _ _ _ xi yj)
    | swap => exact h _ _ _ yj xi
    | comp =>
      constructor
      · rintro ⟨z,za,s,t⟩
        exact ⟨z,za,(h (push z σ) (i+1) 0 xi za).mp s,
          (k (push z σ) 0 (j+1) za yj).mp t⟩
      · rintro ⟨z,za,s,t⟩
        exact ⟨z,za,(h (push z σ) (i+1) 0 xi za).mpr s,
          (k (push z σ) 0 (j+1) za yj).mpr t⟩

def Commutes (m : Rel V) (d : V → V → V) (A B : V) (F : V → V) :=
  ∀ e x y, m x A → m y A → (eval m d A e x y ↔ eval m d B e (F x) (F y))

theorem commutes (ext : Ext m) (dbl : Double m d)
    (src : Transitive m A) (tgt : Transitive m B) (E : Elementary m A B F) :
    Commutes m d A B F := by
  intro e x y xa ya
  have left := emit_code ext dbl src (triple x y y) 0 1 xa ya e
  have lift := E.2 (emit e 0 1) _ (triple_in xa ya ya)
  have right := emit_code ext dbl tgt (fun k => F (triple x y y k)) 0 1 (E.1 _ xa) (E.1 _ ya) e
  exact left.symm.trans (lift.trans right)

def closedF : Form := .all (.all (.ex (ordered 0 2 1)))

theorem closed_code (ext : Ext m) (dbl : Double m d) (tr : Transitive m A)
    (σ : Nat → V) : Sat m A σ closedF ↔ Paired m d A := by
  change (∀ x, m x A → ∀ y, m y A → ∃ z, m z A ∧ Ordered m A z x y) ↔ _
  constructor
  · intro h x y xa ya
    obtain ⟨z,za,ord⟩ := h _ xa _ ya
    exact (abs_pair ext dbl tr za xa ya).mp ord ▸ za
  · intro h x xa y ya
    exact ⟨_,h x y xa ya,(abs_pair ext dbl tr (h _ _ xa ya) xa ya).mpr rfl⟩

theorem paired_target (ext : Ext m) (dbl : Double m d)
    (src : Transitive m A) (tgt : Transitive m B) (E : Elementary m A B F)
    (pa : Paired m d A) {x : V} (xa : m x A) : Paired m d B := by
  have y := (E.2 closedF (fun _ => x) (fun _ => xa)).mp
    ((closed_code ext dbl src _).mpr pa)
  exact (closed_code ext dbl tgt _).mp y

#print axioms commutes
#print axioms paired_target

theorem paired_source (ext : Ext m) (dbl : Double m d)
    (src : Transitive m A) (tgt : Transitive m B) (E : Elementary m A B F)
    (pb : Paired m d B) : Paired m d A := by
  intro x y xa ya
  have z := (E.2 closedF (fun _ => x) (fun _ => xa)).mpr
    ((closed_code ext dbl tgt _).mpr pb)
  exact (closed_code ext dbl src _).mp z _ _ xa ya

theorem Commutes.pair_map (h : Commutes m d A B F) (dbl : Double m d)
    (pa : Paired m d A) {x y : V} (xa : m x A) (ya : m y A) :
    F (pair d x y) = pair d (F x) (F y) := by
  obtain ⟨u,_,eq⟩ := (h (.base .fst) _ _ (pa x y xa ya) xa).mp ⟨y,ya,rfl⟩
  obtain ⟨v,_,eq'⟩ := (h (.base .snd) _ _ (pa x y xa ya) ya).mp ⟨x,xa,rfl⟩
  have recov := (pair_inj dbl (eq.symm.trans eq')).2
  rw [eq,recov]

#print axioms paired_source
#print axioms Commutes.pair_map

end LaverCopy.Traces.Binary
