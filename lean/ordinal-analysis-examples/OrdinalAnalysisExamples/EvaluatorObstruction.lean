import Mathlib.SetTheory.Ordinal.Rank

/-! Generic form of the internal-evaluator obstruction. The ranks are
the ordinary well-founded ranks of the actual child relation, not an
arbitrary numerical assignment. The only closure premise is that an
ignored initial query at the same level is admitted. The finite
reader which asks for a code, evaluates it and reads its result is
represented by its actual root and its reply children. -/
set_option autoImplicit false
set_option warningAsError true

namespace OrdinalAnalysisExamples.EvaluatorObstruction
open Ordinal
noncomputable section

def ceiling {S : Type} (child : S→S→Prop) [WellFounded child] (admitted : S→Prop) :
    Ordinal.{0} := ⨆ q : {q // admitted q}, WellFounded.rank child q.val

theorem rootBelowCeiling {S : Type} {child : S→S→Prop} [WellFounded child]
    {admitted : S→Prop}
    (prefixQuery : ∀ q,admitted q→∃ p,admitted p ∧ child q p)
    (q : S) (hq : admitted q) :
    WellFounded.rank child q < ceiling child admitted := by
  obtain ⟨p,hp,e⟩:=prefixQuery q hq
  exact lt_of_lt_of_le (WellFounded.rank_lt_of_rel e)
    (Ordinal.le_iSup (fun x : {q // admitted q}=>WellFounded.rank child x.val) ⟨p,hp⟩)

/-- No valid-code test is required. The entire family would have to
fit beneath a single admitted reader's initial query, contradicting
cofinality at the ceiling. -/
theorem noInternalCofinalEvaluator {S : Type} {child : S→S→Prop} [WellFounded child]
    {admitted : S→Prop}
    (prefixQuery : ∀ q,admitted q→∃ p,admitted p ∧ child q p)
    (valid : Nat→Prop) (value : Nat→Ordinal.{0})
    (root : S) (hr : admitted root)
    (interprets : ∀ c,valid c→∃ q,child q root ∧ value c≤WellFounded.rank child q) :
    (⨆ c : {c // valid c},value c.val+1) < ceiling child admitted := by
  apply lt_of_le_of_lt _ (rootBelowCeiling prefixQuery root hr)
  apply Ordinal.iSup_le
  intro c
  obtain ⟨q,e,h⟩:=interprets c.val c.property
  exact Order.add_one_le_iff.mpr (lt_of_le_of_lt h (WellFounded.rank_lt_of_rel e))

#print axioms rootBelowCeiling
#print axioms noInternalCofinalEvaluator
end
end OrdinalAnalysisExamples.EvaluatorObstruction
