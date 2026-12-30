import StockSponsorPRADelayedSetReflParsed
import StockModelSourceReflTerm

/-! An actual admitted EqRefl row at an arbitrary model proof, context
and capture canonically splits into Nat or set-variable. No external
semantic typing or relation solver is used in classification. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsor.PRA.Delayed.SetRefl
open Aperture.PRA
open StockModelSourceGrammar (Parsed)
open StockSponsor.Static.Occurrence (inferAt)
variable {M : Type} [Ops M] [Model M]

theorem actual_shape (p c b : M) (parse : Parsed .proof p)
    (tag : Aperture.PRA.head p = lit 26)
    (actual : at1 inferAt.out.pr (pairN p (pairN c b)) ≠ Z) :
    (∃ n : M, p = node2M 26 Z (node1M 0 n) ∧ Parsed .numeral n) ∨
      (∃ s i : M, p = node2M 26 (S s) (node2M 1 s i)) := by
  obtain ⟨s,t,rfl,typed⟩ := payload p parse tag
  have checked := (StockModelSourceReflTerm.actual s t c b parse actual).2
  have h := StockModelSourceReflTerm.sort t s c
    (fun e => StockModelSourceGrammar.syntax_nonzero .term (by decide) (e ▸ typed))
    checked
  rcases term_payload t typed with ⟨n,rfl,pn⟩|⟨r,i,rfl⟩
  · rw [fieldM_node1_0,lit_zero,ite_eq_left rfl] at h
    exact .inl ⟨n,congrArg (fun q : M => node2M 26 q (node1M 0 n)) h.symm,pn⟩
  · rw [fieldM_node2_0,lit_one,ite_eq_right oneNeZero,fieldM_node2_1] at h
    exact .inr ⟨r,i,congrArg (fun q : M => node2M 26 q (node2M 1 r i)) h.symm⟩

#print axioms actual_shape
end StockSponsor.PRA.Delayed.SetRefl
