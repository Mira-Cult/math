import TMLibPA.UnaryTrace

/-! Small actual object-PA projection calculus for open native trace
witnesses. Unlike standard-model validation, the exported lemmas
are proof constructors in the specified Hilbert calculus. -/
namespace TMLibPA.TraceWitness

open BeeperPA.Spec.PA BeeperPA.PAControls TMLibPA.Trace3
set_option autoImplicit false

private theorem postComp (a : Form) {b c : Form} (bc : Derives (.imp b c)) :
    Derives (.imp (.imp a b) (.imp a c)) :=
  Derives.mp (Derives.k2 a b c) (Derives.mp (Derives.k1 (.imp b c) a) bc)

private theorem preComp (c : Form) {a b : Form} (ab : Derives (.imp a b)) :
    Derives (.imp (.imp b c) (.imp a c)) :=
  Derives.mp (imp_swap (imp_syl (Derives.k1 (.imp b c) a) (Derives.k2 a b c))) ab

private theorem contraRule (a b : Form) :
    Derives (.imp (.imp a b) (.imp (.neg b) (.neg a))) :=
  imp_syl (imp_syl (postComp a (dni b)) (preComp (.neg (.neg b)) (dne a)))
    (Derives.k3 (.neg b) (.neg a))

theorem and_ctx {g a b : Form} (ha : Derives (.imp g a)) (hb : Derives (.imp g b)) :
    Derives (.imp g (.and a b)) := by
  let key := Form.imp a (.neg b)
  have discharge : Derives (.imp a (.imp key (.neg b))) := imp_swap (imp_id key)
  have first := imp_syl ha discharge
  have second := imp_syl hb (dni b)
  exact imp_mp_ctx (imp_syl first (contraRule key (.neg b))) second

theorem ex_mono (x : Nat) {a b : Form} (h : Derives (.imp a b)) :
    Derives (.imp (.ex x a) (.ex x b)) :=
  contrapos (Derives.mp (Derives.allDist x (.neg b) (.neg a)) (Derives.gen x (contrapos h)))

/-- The exact numeric register slots returned by the trace author. -/
def registers (p : Form) : Form :=
  .ex 2 (.ex 3 (.ex 4 (.ex 5 (.ex 6 (.ex 7 p)))))

theorem register_mono {a b : Form} (h : Derives (.imp a b)) :
    Derives (.imp (registers a) (registers b)) :=
  ex_mono 2 (ex_mono 3 (ex_mono 4 (ex_mono 5 (ex_mono 6 (ex_mono 7 h)))))

def rowAtZero (init : PosForm) : Form := (Trace3Seed.withRow pre .zero init).toForm
def rowStep (step : PosForm) : Form :=
  (Trace3Seed.withRow pre (.var 10) (Trace3Seed.withRow post (.succ (.var 10)) step)).toForm

def lawful (step : PosForm) (clock : Term) : Form := .bAll 10 clock (rowStep step)
def checkedSpine (init step : PosForm) (clock : Term) : Form :=
  .and (rowAtZero init) (lawful step clock)

/-- Retain the authentic opening and whole lawful history while making
one guarded extraction at any syntactically safe object-language index.
The existential registers are the same witnesses used by the trace. -/
def reveal (init step finish : PosForm) (clock index : Term) : Form :=
  registers (.and (.and (rowAtZero init)
      (.and (lawful step clock) (Trace3Seed.withRow pre clock finish).toForm))
    ((.imp (.lt (.var 10) clock) (rowStep step) : Form).subst 10 index))

theorem project_spine (init step finish : PosForm) (clock : Term) :
    Derives (.imp (Trace3Seed.trace init step finish clock).toForm
      (registers (checkedSpine init step clock))) := by
  let p := rowAtZero init
  let q := lawful step clock
  let r := (Trace3Seed.withRow pre clock finish).toForm
  change Derives (.imp (registers (.and p (.and q r))) (registers (.and p q)))
  exact register_mono (and_ctx (and_left _ _) (imp_syl (and_right _ _) (and_left _ _)))

theorem reveal_one (init step finish : PosForm) (clock index : Term)
    (safe : SafeSubst 10 index (.imp (.lt (.var 10) clock) (rowStep step))) :
    Derives (.imp (Trace3Seed.trace init step finish clock).toForm
      (reveal init step finish clock index)) := by
  let p := rowAtZero init
  let q := lawful step clock
  let r := (Trace3Seed.withRow pre clock finish).toForm
  let selected := (.imp (.lt (.var 10) clock) (rowStep step) : Form).subst 10 index
  change Derives (.imp (registers (.and p (.and q r)))
    (registers (.and (.and p (.and q r)) selected)))
  have mid : Derives (.imp (.and p (.and q r)) q) :=
    imp_syl (and_right _ _) (and_left _ _)
  have extract : Derives (.imp q selected) := Derives.allElim 10 index _ safe
  exact register_mono (and_ctx (imp_id _) (imp_syl mid extract))

/-- Structural decision, so clients can check binder freshness without
native code evaluation, a semantic closure assumption or a sorry. -/
def safeDec (x : Nat) (t : Term) : (p : Form) → Decidable (SafeSubst x t p)
  | .eq _ _ => isTrue trivial
  | .lt _ _ => isTrue trivial
  | .neg p => safeDec x t p
  | .imp p q => by
    letI := safeDec x t p
    letI := safeDec x t q
    exact inferInstanceAs (Decidable (SafeSubst x t p ∧ SafeSubst x t q))
  | .all y p => by
    letI := safeDec x t p
    exact inferInstanceAs (Decidable (y = x ∨ (y ∉ t.vars ∧ SafeSubst x t p)))

instance (x : Nat) (t : Term) (p : Form) : Decidable (SafeSubst x t p) :=
  safeDec x t p

end TMLibPA.TraceWitness
