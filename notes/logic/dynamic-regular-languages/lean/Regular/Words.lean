module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Option
public import Regular.Positions
public import Regular.Rank
public import Regular.Syntax

/-!
# Meaning of a dynamic program on a language

A program is fixed before choosing the size of the domain or any edits.
The input starts with no letters and is updated in chronological order,
independently of the auxiliary state. We compare the answer to mathlib's
language semantics on the list of occupied slots.
-/

@[expose] public section

namespace UnaryDyn

variable {α Q U A : Type} {n k : ℕ}

noncomputable def Program.execute (P : Program A U k) (edits : List (Fin n × A)) : State U n :=
  edits.foldl (fun s e => P.step s e.1 e.2) (P.start n)

theorem Program.execute_snoc (P : Program A U k) (edits : List (Fin n × A)) (i : Fin n) (a : A) :
    P.execute (edits ++ [(i, a)]) = P.step (P.execute edits) i a := by
  simp [Program.execute]

/-- Correct on all finite domains and all finite histories, including the empty history. -/
def Maintains (P : Program (Option α) U k) (L : Language α) : Prop :=
  ∀ (n : ℕ) (edits : List (Fin n × Option α)),
    (P.execute edits).answer = true ↔ word (slotsAfter edits) ∈ L

/-- One fixed finite unary vocabulary. The bound `k` is per unary update
formula. The answer is updated by a quantifier-free formula. -/
def UnaryExistential (L : Language α) (k : ℕ) : Prop :=
  ∃ U : Type, Finite U ∧ ∃ P : Program (Option α) U k, Maintains P L

/-- Empty slots act by the identity on the automaton's states. -/
def action (M : DFA α Q) : Option α → Tr Q
  | none => id
  | some a => fun q => M.step q a

theorem run_filterMap (M : DFA α Q) (u : List (Option α)) (q : Q) :
    run (u.map (action M)) q = M.evalFrom q (u.filterMap id) := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    cases a with
    | none => exact ih q
    | some a => exact ih (M.step q a)

theorem run_word (M : DFA α Q) (w : Fin n → Option α) :
    run (List.ofFn (action M ∘ w)) M.start = M.eval (word w) := by
  rw [← List.map_ofFn]
  exact run_filterMap M _ _

/-- The edit sees the two old strict sides. The written slot supplies
the single intervening transition, even for erasure and repeated writes. -/
theorem eval_put (M : DFA α Q) (w : Fin n → Option α) (i : Fin n) (s : Option α) :
    M.eval (word (put w i s)) =
      thenT (run (segment (action M ∘ w) 0 i))
        (thenT (action M s) (run (segment (action M ∘ w) (i.val + 1) n))) M.start := by
  rw [← run_word, map_put, ← segment_full, segment_put _ _ _ (Nat.zero_le _) i.isLt,
    run_append, run_cons]

end UnaryDyn
