module

public import Regular.Avoid
public import Regular.Compiler
public import Regular.Update

/-!
# Every regular language admits unary existential dynamic maintenance

For a DFA with `d` states, each unary update formula has `d - 1` witnesses,
possibly unused. The single answer formula for each write is quantifier-free.
The program uses only order and old unary bits, with constant initialization.
See `Regular.Syntax` for the syntax and simultaneous semantics, and
`Regular.Words` for the uniform correctness condition.

This formalizes the ordered-witness construction. We index witnesses
by possible ranks 2 through `d`, skipping ranks not visited by a scan.
-/

@[expose] public section

namespace UnaryDyn

variable {α Q : Type}

/-- After every chronological edit sequence, each decoded label gives the
two exact families of summaries, and the current answer is already correct. -/
theorem execute_correct [Finite α] [Fintype Q] (M : DFA α Q)
    {n : ℕ} (edits : List (Fin n × Option α)) :
    (∀ x, (rule M).decode (((rule M).compile.execute edits).bits x) =
      label (action M ∘ slotsAfter edits) x) ∧
    (((rule M).compile.execute edits).answer = true ↔ word (slotsAfter edits) ∈ M.accepts) := by
  classical
  induction edits using List.reverseRecOn with
  | nil =>
    constructor
    · intro x
      exact ((rule M).decode_start n x).trans (label_start x).symm
    · change ((rule M).compile.start n).answer = true ↔
        word (fun _ : Fin n => none) ∈ M.accepts
      rw [Machine.answer_start, word_empty, DFA.mem_accepts, DFA.eval_nil]
      exact decide_eq_true_iff
  | append_singleton edits edit ih =>
    obtain ⟨i, s⟩ := edit
    rw [Program.execute_snoc, slotsAfter_snoc]
    constructor
    · intro x
      rw [Machine.decode_step _ _ _ _ _ ih.1, map_put]
      exact rule_correct M _ _ _ _
    · rw [Machine.answer_step _ _ _ _ _ ih.1]
      exact rule_answer M _ _ _

/-- The explicit compiled program works for every finite domain size. -/
theorem compiled_maintains [Finite α] [Fintype Q] (M : DFA α Q) :
    Maintains (rule M).compile M.accepts :=
  fun _ edits => (execute_correct M edits).2

/-- A fixed DFA gives a single finite program with the claimed witness bound. -/
theorem dfa_unary_existential [Finite α] [Fintype Q] (M : DFA α Q) :
    UnaryExistential M.accepts (Fintype.card Q - 1) :=
  ⟨(rule M).Aux, inferInstance, (rule M).compile, compiled_maintains M⟩

/-- All regular languages over finite alphabets in the single-slot model. -/
theorem regular_unary_existential [Finite α] (L : Language α) (h : L.IsRegular) :
    ∃ k, UnaryExistential L k := by
  obtain ⟨Q, _, M, rfl⟩ := h
  exact ⟨_, dfa_unary_existential M⟩

/-- In particular, adjacent letters in the compressed word ignore all erased slots. -/
theorem avoidsDouble_unary_existential [Finite α] (a : α) :
    UnaryExistential (avoidsDouble a) 2 := by
  simpa only [avoidDFA_accepts, Fintype.card_option, Fintype.card_bool] using
    dfa_unary_existential (avoidDFA a)

/-- The binary no-aa language, encoding `a` by `true` and `b` by `false`. -/
theorem no_aa : UnaryExistential ({w | ¬ [true, true] <:+: w} : Language Bool) 2 :=
  avoidsDouble_unary_existential true

end UnaryDyn
