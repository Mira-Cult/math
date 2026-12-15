module

public import Regular.Syntax
public import Mathlib.Data.Fintype.Option

/-!
# Compilation of local tests to unary existential formulas

Every predicate on a finite table of order and unary observations has a
quantifier-free formula. For an update, store the arguments of the label
decoder. This allows arbitrary Boolean use of the *old* tests. Each new
test bit uses one existential block with a quantifier-free matrix.
-/

@[expose] public section

noncomputable section

namespace UnaryDyn

open scoped Classical

variable {A U V Z I : Type} {k n : ℕ}

namespace QF

def allList {ι : Type} (f : ι → QF U V) : List ι → QF U V
  | [] => .top
  | i :: t => .conj (f i) (allList f t)

private theorem eval_allList {ι : Type} (f : ι → QF U V) (t : List ι)
    (b : V → U → Bool) (r : V → V → Prop) :
    (allList f t).eval b r ↔ ∀ i ∈ t, (f i).eval b r := by
  induction t with
  | nil => simp [allList, eval]
  | cons i t ih => simp [allList, eval, ih]

/-- Conjunction over a fixed finite index set, expanded into the syntax. -/
def all {ι : Type} [Finite ι] (f : ι → QF U V) : QF U V :=
  letI := Fintype.ofFinite ι
  allList f Finset.univ.toList

private theorem eval_all {ι : Type} [Finite ι] (f : ι → QF U V)
    (b : V → U → Bool) (r : V → V → Prop) :
    (all f).eval b r ↔ ∀ i, (f i).eval b r := by
  simp [all, eval_allList]

def literal (p : Prop) (φ : QF U V) : QF U V := if p then φ else .neg φ

private theorem eval_literal (p : Prop) (φ : QF U V)
    (b : V → U → Bool) (r : V → V → Prop) :
    (literal p φ).eval b r ↔ (φ.eval b r ↔ p) := by
  by_cases h : p <;> simp [literal, h, eval]

variable [Finite U] [Finite V]

/-- A conjunction specifying one row of a truth table, including the
strict order comparisons. Inconsistent rows cannot match actual data. -/
def row (c : V → U → Bool) (s : V → V → Prop) : QF U V :=
  .conj (all fun v => all fun u => literal (c v u = true) (.bit v u))
    (all fun v => all fun w => literal (s v w) (.lt v w))

private theorem eval_row (c : V → U → Bool) (s : V → V → Prop)
    (b : V → U → Bool) (r : V → V → Prop) :
    (row c s).eval b r ↔ b = c ∧ r = s := by
  simp only [row, eval, eval_all, eval_literal]
  constructor
  · rintro ⟨hb, hr⟩
    exact ⟨funext fun v => funext fun u => Bool.eq_iff_iff.mpr (hb v u),
           funext fun v => funext fun w => propext (hr v w)⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- Exclude each row on which `P` fails. All choices are made when
building the finite formula, independent of domain size. -/
def table (P : (V → U → Bool) → (V → V → Prop) → Prop) : QF U V :=
  all fun c => all fun s => if P c s then .top else .neg (row c s)

theorem eval_table (P : (V → U → Bool) → (V → V → Prop) → Prop)
    (b : V → U → Bool) (r : V → V → Prop) :
    (table P).eval b r ↔ P b r := by
  simp only [table, eval_all]
  constructor
  · intro h
    by_contra hn
    simpa [hn, eval, eval_row] using h b r
  · intro h c s
    split
    · exact True.intro
    · intro hc
      obtain ⟨rfl, rfl⟩ := (eval_row c s b r).mp hc
      contradiction

end QF

namespace Machine

/-- A record of both labels, the comparison and the operation. The
distinguished value `none` is reserved for constant initialization. -/
abbrev Core (A Z : Type) := Option (Z × Z × Ordering × A)

/-- One unary predicate for each possible record and a separate unary
predicate for each test. -/
def Aux (_M : Machine A Z I k) : Type := Core A Z ⊕ I

variable (M : Machine A Z I k)

instance [Finite A] [Finite Z] [Finite I] : Finite M.Aux := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite Z
  let := Fintype.ofFinite I
  unfold Aux Core
  infer_instance

def record (c : Core A Z) (t : Core A Z) : Bool := decide (c = t)

private theorem record_injective : Function.Injective (record (A := A) (Z := Z)) := by
  intro c c' h
  have ht : record c c' = true := by rw [h]; simp [record]
  simpa [record] using ht

def pack (c : Core A Z) (e : I → Bool) : M.Aux → Bool :=
  Sum.elim (record c) e

/-- Applied only to old bits. The inverse can be arbitrary on
inconsistent record bits. -/
def decode (b : M.Aux → Bool) : Z :=
  match Function.invFun (record (A := A) (Z := Z)) (fun t => b (.inl t)) with
  | none => M.initial
  | some (zx, zi, o, a) => M.D zx zi o a (fun j => b (.inr j))

theorem decode_pack (c : Core A Z) (e : I → Bool) :
    M.decode (M.pack c e) =
      match c with
      | none => M.initial
      | some (zx, zi, o, a) => M.D zx zi o a e := by
  have inv : Function.invFun record (fun t => M.pack c e (.inl t)) = c :=
    Function.leftInverse_invFun record_injective c
  unfold decode
  rw [inv]
  rfl

/-- Comparison recovered using only two order atoms. -/
def direction (r : Var k → Var k → Prop) : Ordering :=
  if r (.inl false) (.inl true) then .lt
  else if r (.inl true) (.inl false) then .gt else .eq

private theorem direction_env (x i : Fin n) (p : Fin k → Fin n) :
    direction (fun v w => env x i p v < env x i p w) = cmp x i := by
  by_cases h : x < i <;> by_cases h' : i < x <;> simp [direction, env, cmp, h, h']

/-- The left summand only copies old observations. The right summand
evaluates one test matrix, with its own witness variables. -/
def matrix (a : A) (u : M.Aux) (b : Var k → M.Aux → Bool) (r : Var k → Var k → Prop) :
    Prop :=
  let zx := M.decode (b (.inl false))
  let zi := M.decode (b (.inl true))
  match u with
  | .inl t => some (zx, zi, direction r, a) = t
  | .inr j => M.tests j a (direction r) zx zi (fun l => M.decode (b (.inr l))) r

variable [Finite A] [Finite Z] [Finite I]

/-- The compiled program is independent of `n`, and all its predicates
are updated simultaneously. -/
def compile : Program A M.Aux k where
  init := M.pack none (fun _ => false)
  initAnswer := M.initAnswer
  update a u := QF.table (M.matrix a u)
  reply a := QF.table (fun b _ => M.ans a (M.decode (b ())) = true)

theorem decode_start (n : ℕ) (x : Fin n) :
    M.decode ((M.compile.start n).bits x) = M.initial :=
  M.decode_pack none (fun _ => false)

theorem answer_start (n : ℕ) :
    (M.compile.start n).answer = M.initAnswer :=
  rfl

theorem answer_step (s : State M.Aux n) (i : Fin n) (a : A) (L : Fin n → Z)
    (h : ∀ y, M.decode (s.bits y) = L y) :
    (M.compile.step s i a).answer = M.ans a (L i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Program.step, compile, decide_eq_true_iff, QF.eval_table, h]

/-- The tuple fields are copied into the first summand independently of
the new tests. For these fields the existential witnesses can all equal
`i`, which exists whenever an update is made. -/
theorem bits_step (s : State M.Aux n) (i : Fin n) (a : A) (L : Fin n → Z)
    (h : ∀ y, M.decode (s.bits y) = L y) (x : Fin n) :
    (M.compile.step s i a).bits x =
      M.pack (some (L x, L i, cmp x i, a)) (M.testBits L x i a) := by
  funext u
  apply Bool.eq_iff_iff.mpr
  simp only [Program.step, compile, decide_eq_true_iff, QF.eval_table]
  cases u with
  | inl t =>
    simp only [matrix, direction_env]
    simp only [Function.comp_apply, env, h, pack,
               Sum.elim_inl, record, decide_eq_true_iff]
    exact ⟨fun ⟨_, h'⟩ => h', fun h' => ⟨fun _ => i, h'⟩⟩
  | inr j =>
    simp only [matrix, direction_env]
    simp only [Function.comp_apply, env, h, pack,
               Sum.elim_inr, testBits_eq_true]
    rfl

theorem decode_step (s : State M.Aux n) (i : Fin n) (a : A) (L : Fin n → Z)
    (h : ∀ y, M.decode (s.bits y) = L y) (x : Fin n) :
    M.decode ((M.compile.step s i a).bits x) =
      M.D (L x) (L i) (cmp x i) a (M.testBits L x i a) := by
  rw [M.bits_step s i a L h x]
  exact M.decode_pack _ _

end Machine

end UnaryDyn
