import BeeperPA.PAOrdinalAnalysis

/-!
# A machine-independent PA recurrence criterion

No binary machine, alphabet, initial configuration, or native trace encoding
is built into the theorem. A front end supplies only the checked arithmetic
meaning of its event formula. The lower uses the published syntactic PA
proof and extracted witness bound; the negation uses the separate checked
external soundness theorem.
-/

namespace TMLibPA

open BeeperPA
open BeeperPA.Ordinal
open BeeperPA.Spec.PA

/-- All epsilon-zero witnesses fail on concrete instances of R. No
computability or existence of an unbounded witness is implicit here. -/
def DefeatsBounds (R : Nat → Nat → Prop) : Prop :=
  ∀ a : E0, ∃ n : Nat, 1 ≤ n ∧ ∀ t : Nat, t ≤ E0.F a n → ¬ R n t

/-- A reusable proof-extraction obstruction for a supplied exact
Sigma-1 body and the actual first-order PA syntax. -/
theorem not_derives_allEx_of_defeatsBounds
    {R : Nat → Nat → Prop} {body : Form}
    (hSigma : Sigma1Form body)
    (hFree : ∀ v ∈ body.freeVars, v = 0 ∨ v = 1)
    (exactBody : ∀ env : Env, body.holds env ↔ R (env 0) (env 1))
    (bad : DefeatsBounds R) :
    ¬ Derives (.all 0 (.ex 1 body)) := by
  intro d
  obtain ⟨a,bound⟩ := pa_derives_pi02_bounded_pos hSigma hFree d
  obtain ⟨n,nN,no⟩ := bad a
  obtain ⟨t,bt,ht⟩ := bound n nN
  let env : Env := Env.update (Env.update (fun _ => 0) 0 n) 1 t
  have v0 : env 0=n := by simp [env,Env.update]
  have v1 : env 1=t := by simp [env,Env.update]
  have w := (exactBody env).mp (ht env v0 v1)
  rw [v0,v1] at w
  exact no t bt w

/-- Exact event formula at the clock variable 1. The checker of the native
trace, not the proof-extraction backend, must establish all three fields. -/
structure EventFormula (Event : Nat → Prop) where
  formulaAt : Form
  clockOnly : ∀ v ∈ formulaAt.freeVars, v = 1
  sigma1 : Sigma1Form formulaAt
  exact : ∀ env : Env, formulaAt.holds env ↔ Event (env 1)

def Recurs (Event : Nat → Prop) : Prop :=
  ∀ n : Nat, ∃ t : Nat, n ≤ t ∧ Event t

def HasLongQuietIntervals (Event : Nat → Prop) : Prop :=
  ∀ a : E0, ∃ N T : Nat, 1 ≤ N ∧ E0.F a N < T ∧
    ∀ t : Nat, N ≤ t → t < T → ¬Event t

def DefeatsEventBounds (Event : Nat → Prop) : Prop :=
  DefeatsBounds (fun n t => n ≤ t ∧ Event t)

theorem defeatsEventBounds_of_quiet {Event : Nat → Prop}
    (h : HasLongQuietIntervals Event) : DefeatsEventBounds Event := by
  intro a
  obtain ⟨N,T,positive,large,quiet⟩ := h a
  exact ⟨N,positive,fun t upper hit => quiet t hit.1 (Nat.lt_of_le_of_lt upper large) hit.2⟩

namespace EventFormula

variable {Event : Nat → Prop} (F : EventFormula Event)

/-- Actual designated pre-move clock with its lower bound, not an output
count or a designated state reached by an unobserved intermediate step. -/
def body : Form := .and (.le (.var 0) (.var 1)) F.formulaAt

def recurrence : Form := .all 0 (.ex 1 F.body)

theorem body_sigma1 : Sigma1Form F.body := .and (.le _ _) F.sigma1

theorem body_free : ∀ v ∈ F.body.freeVars, v = 0 ∨ v = 1 := by
  intro v hv
  simp only [body,Form.and,Form.le,Form.freeVars,Term.vars,List.mem_append] at hv
  rcases hv with hb|he
  · simpa using hb
  · exact Or.inr (F.clockOnly _ he)

theorem body_exact (env : Env) : F.body.holds env ↔ env 0 ≤ env 1 ∧ Event (env 1) := by
  classical
  unfold body
  simp only [Form.and,Form.le,Form.holds,Term.eval,Nat.lt_succ_iff]
  rw [F.exact env]
  simp

theorem recurrence_closed : F.recurrence.freeVars = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  simp only [recurrence,Form.ex,Form.freeVars,List.mem_filter,ne_eq,
    bne_iff_ne] at hv
  rcases F.body_free v hv.1.1 with h|h
  · exact hv.2 h
  · exact hv.1.2 h

/-- Exact semantic comparison in every environment, not merely in the
zero environment or one bounded prefix. -/
theorem recurrence_exact (env : Env) : F.recurrence.holds env ↔ Recurs Event := by
  classical
  change (∀ n, ¬∀ t, ¬F.body.holds ((env.update 0 n).update 1 t)) ↔ Recurs Event
  constructor
  · intro h n
    have ex : ∃ t, F.body.holds ((env.update 0 n).update 1 t) := by
      apply Classical.byContradiction
      intro none
      exact h n (fun t ht => none ⟨t,ht⟩)
    obtain ⟨t,ht⟩ := ex
    exact ⟨t, by simpa [Env.update] using (F.body_exact _).mp ht⟩
  · intro h n no
    obtain ⟨t,ht⟩ := h n
    exact no t ((F.body_exact _).mpr (by simpa [Env.update] using ht))

theorem no_proof (bad : DefeatsEventBounds Event) : ¬ Derives F.recurrence :=
  not_derives_allEx_of_defeatsBounds F.body_sigma1 F.body_free F.body_exact bad

theorem no_proof_of_quiet (quiet : HasLongQuietIntervals Event) : ¬ Derives F.recurrence :=
  F.no_proof (defeatsEventBounds_of_quiet quiet)

/-- This is a metatheorem in Lean, not a PA derivation of its own soundness.
The existing PA soundness proof runs in the standard natural model. -/
theorem no_refutation (actual : Recurs Event) : ¬ Derives (.neg F.recurrence) := by
  intro d
  let env : Env := fun _ => 0
  have neg := pa_sound_inf d env
  exact neg ((F.recurrence_exact env).mpr actual)

theorem independent_of_quiet_and_true
    (quiet : HasLongQuietIntervals Event) (actual : Recurs Event) :
    ¬ Derives F.recurrence ∧ ¬ Derives (.neg F.recurrence) :=
  ⟨F.no_proof_of_quiet quiet, F.no_refutation actual⟩


/-- A checked all-time observer equivalence allows the same *unchanged*
arithmetic sentence to be used at another external interface. Finite
replay or a one-sided observation implication is not sufficient. -/
def transport {Other : Nat → Prop} (same : ∀ t, Event t ↔ Other t) :
    EventFormula Other :=
  ⟨F.formulaAt,F.clockOnly,F.sigma1,fun env => (F.exact env).trans (same _)⟩

@[simp] theorem transport_recurrence {Other : Nat → Prop} (same : ∀ t, Event t ↔ Other t) :
    (F.transport same).recurrence = F.recurrence := rfl

end EventFormula
end TMLibPA
