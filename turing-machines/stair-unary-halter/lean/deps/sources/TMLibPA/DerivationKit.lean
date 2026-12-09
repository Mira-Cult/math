import BeeperPA.PAControls

/-! Witness-block operations that construct object proofs. No machine,
trace format, arithmetic interpretation or model is imported. -/
namespace TMLibPA.DerivationKit
open BeeperPA.Spec.PA BeeperPA.PAControls
set_option autoImplicit false

def existsBlock (slots : List Nat) (p : Form) : Form :=
  slots.foldr Form.ex p

def forallBlock (slots : List Nat) (p : Form) : Form :=
  slots.foldr Form.all p

/-- No variable still owned by the block may escape in the result. -/
def FreshFor (slots : List Nat) (p : Form) : Prop :=
  ∀ i ∈ slots, i ∉ p.freeVars

private theorem allCtx (x : Nat) {g p : Form} (hf : x ∉ g.freeVars)
    (h : Derives (.imp g p)) : Derives (.imp g (.all x p)) :=
  imp_syl (Derives.allVacuous x g hf)
    (Derives.mp (Derives.allDist x g p) (Derives.gen x h))

private theorem existsMonoOne (x : Nat) {a b : Form} (h : Derives (.imp a b)) :
    Derives (.imp (.ex x a) (.ex x b)) :=
  contrapos (Derives.mp (Derives.allDist x (.neg b) (.neg a))
    (Derives.gen x (contrapos h)))

private theorem existsReleaseOne (x : Nat) {a b : Form} (hf : x ∉ b.freeVars)
    (h : Derives (.imp a b)) : Derives (.imp (.ex x a) b) := by
  have hp : x ∉ (Form.neg b).freeVars := hf
  exact imp_syl (contrapos (allCtx x hp (contrapos h))) (dne _)

/-- A local PA proof under opened witnesses changes the body while
retaining exactly the same quantified slots. -/
theorem exists_mono (slots : List Nat) {a b : Form} (h : Derives (.imp a b)) :
    Derives (.imp (existsBlock slots a) (existsBlock slots b)) := by
  induction slots with
  | nil => exact h
  | cons i tail ih => exact existsMonoOne i ih

/-- Remove a client-selected block only with explicit hygiene. -/
theorem exists_release (slots : List Nat) {a b : Form} (hf : FreshFor slots b)
    (h : Derives (.imp a b)) : Derives (.imp (existsBlock slots a) b) := by
  induction slots with
  | nil => exact h
  | cons i tail ih =>
    exact existsReleaseOne i (hf i (by simp)) (ih (fun j hj => hf j (by simp [hj])))

/-- Generalize client-selected counters while keeping the context fixed. -/
theorem forall_on_context (slots : List Nat) {g a : Form} (hf : FreshFor slots g)
    (h : Derives (.imp g a)) : Derives (.imp g (forallBlock slots a)) := by
  induction slots with
  | nil => exact h
  | cons i tail ih =>
    exact allCtx i (hf i (by simp)) (ih (fun j hj => hf j (by simp [hj])))

theorem freshFor_iff (slots : List Nat) (p : Form) :
    FreshFor slots p ↔ (slots.any (fun i => p.freeVars.contains i)) = false := by
  simp only [FreshFor, List.any_eq_false, List.contains_iff_mem]

def freshForDec (slots : List Nat) (p : Form) : Decidable (FreshFor slots p) :=
  decidable_of_iff ((slots.any (fun i => p.freeVars.contains i)) = false)
    (freshFor_iff slots p).symm

#print axioms exists_mono
#print axioms exists_release
#print axioms forall_on_context
end TMLibPA.DerivationKit
