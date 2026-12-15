module

public import OneWitness

/-!
# Axiom inventory for one-witness maintenance

The example expands the uniformity and witness bound at the language
interface. The queries cover the marker count, interval test, edits,
compiled program, and main theorems.
-/

@[expose] public section

open UnaryDyn

example {α : Type} [Finite α] (L : Language α) (h : L.IsRegular) :
    ∃ U : Type, Finite U ∧ ∃ P : Program (Option α) U 1,
      ∀ (n : ℕ) (edits : List (Fin n × Option α)),
        (P.execute edits).answer = true ↔ word (slotsAfter edits) ∈ L :=
  regular_one_witness L h

#print axioms UnaryDyn.OneWitness.suffix_of_mark
#print axioms UnaryDyn.OneWitness.Fails.summary
#print axioms UnaryDyn.OneWitness.Fails.mark_seed
#print axioms UnaryDyn.OneWitness.fails_of_hit
#print axioms UnaryDyn.OneWitness.feasible_cut
#print axioms UnaryDyn.OneWitness.summaries_le
#print axioms UnaryDyn.OneWitness.early_card
#print axioms UnaryDyn.OneWitness.ordinal_eq
#print axioms UnaryDyn.OneWitness.ordinal_le
#print axioms UnaryDyn.OneWitness.scanRank_lt_iff_residue
#print axioms UnaryDyn.OneWitness.late_put
#print axioms UnaryDyn.OneWitness.adjust_eq
#print axioms UnaryDyn.OneWitness.extended_start
#print axioms UnaryDyn.OneWitness.test_lt
#print axioms UnaryDyn.OneWitness.test_gt
#print axioms UnaryDyn.OneWitness.update_correct
#print axioms UnaryDyn.OneWitness.answer_correct
#print axioms UnaryDyn.OneWitness.execute_correct
#print axioms UnaryDyn.OneWitness.compiled_maintains
#print axioms UnaryDyn.dfa_one_witness
#print axioms UnaryDyn.regular_one_witness
#print axioms UnaryDyn.avoidsDouble_one_witness
#print axioms UnaryDyn.no_aa_one_witness
