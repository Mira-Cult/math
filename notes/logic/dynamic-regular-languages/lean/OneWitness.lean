module

public import OneWitness.Machine
public import Regular.Avoid
public import Regular.Compiler

/-!
# Every regular language admits unary updates with one existential witness

We use the single-slot edits of Barloy, Tschirbs, Vortmeier and
Zeume, *Algebraic Characterizations of Classes of Regular Languages in
DynFO*, STACS 2026, §2.1, DOI 10.4230/LIPIcs.STACS.2026.9. The program
uses only order and old unary bits, as formalized in `Regular.Syntax` and
`Regular.Words`. It is fixed before the domain and edit history are chosen.

At each threshold a prefix count of marked slots modulo the state count
plus one allows a single witness to certify the interval rank test. The
finite decoder also uses the interval product to update these counts.
`Regular.Compiler` assigns one existential variable to each unary update,
possibly unused. The answer formula is quantifier-free.
-/

@[expose] public section

namespace UnaryDyn

variable {α Q : Type}

namespace OneWitness

/-- After every chronological sequence of edits each position decodes
to both the exact original summaries and the exact prefix residues.
The answer bit already describes the current compressed word. -/
theorem execute_correct [Finite α] [Fintype Q] (M : DFA α Q)
    {n : ℕ} (edits : List (Fin n × Option α)) :
    (∀ x, (machine M).decode (((machine M).compile.execute edits).bits x) =
      extended (action M ∘ slotsAfter edits) x) ∧
    (((machine M).compile.execute edits).answer = true ↔ word (slotsAfter edits) ∈ M.accepts) := by
  classical
  induction edits using List.reverseRecOn with
  | nil =>
    constructor
    · intro x
      exact ((machine M).decode_start n x).trans (extended_start M x).symm
    · change ((machine M).compile.start n).answer = true ↔
        word (fun _ : Fin n => none) ∈ M.accepts
      rw [Machine.answer_start, word_empty, DFA.mem_accepts, DFA.eval_nil]
      exact decide_eq_true_iff
  | append_singleton edits edit ih =>
    obtain ⟨i, s⟩ := edit
    rw [Program.execute_snoc, slotsAfter_snoc]
    constructor
    · intro x
      rw [Machine.decode_step _ _ _ _ _ ih.1, map_put]
      exact update_correct M _ _ _ _
    · rw [Machine.answer_step _ _ _ _ _ ih.1]
      exact answer_correct M _ _ _

theorem compiled_maintains [Finite α] [Fintype Q] (M : DFA α Q) :
    Maintains (machine M).compile M.accepts :=
  fun _ edits => (execute_correct M edits).2

end OneWitness

/-- The witness bound is independent of the number of automaton states. -/
theorem dfa_one_witness [Finite α] [Fintype Q] (M : DFA α Q) :
    UnaryExistential M.accepts 1 :=
  ⟨(OneWitness.machine M).Aux, inferInstance, (OneWitness.machine M).compile,
    OneWitness.compiled_maintains M⟩

/-- Each regular language over a finite alphabet admits one finite unary
program with at most one existentially quantified variable per update formula. -/
theorem regular_one_witness [Finite α] (L : Language α) (h : L.IsRegular) :
    UnaryExistential L 1 := by
  obtain ⟨Q, _, M, rfl⟩ := h
  exact dfa_one_witness M

/-- The absence of two consecutive copies of a fixed letter in the compressed word. -/
theorem avoidsDouble_one_witness [Finite α] (a : α) :
    UnaryExistential (avoidsDouble a) 1 := by
  rw [← avoidDFA_accepts]
  exact dfa_one_witness (avoidDFA a)

/-- The binary language avoiding adjacent copies of `a`, encoding `a` by `true`. -/
theorem no_aa_one_witness :
    UnaryExistential ({w | ¬ [true, true] <:+: w} : Language Bool) 1 :=
  avoidsDouble_one_witness true

end UnaryDyn
