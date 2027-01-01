import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressNativeRelation
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemSyntax
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
open Aperture.Bridge PRSource UniformHenkin
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol

/-- A quantifier-free matrix only reads the finite displayed oracle
arguments. Both polarities are preserved and all non-oracle literals
are interpreted by the actual term model unchanged. -/
theorem matrixOracleAgree (i : Nat) (A : Formula) (hf : Prenex.QF A)
    (X Y : M→Prop) (ρ : Nat→M)
    (h : ∀ t∈oracleTerms i A,X (s.termValue ES HE t ρ)↔Y (s.termValue ES HE t ρ)) :
    s.evalWith ES HE i X A ρ↔s.evalWith ES HE i Y A ρ := by
  induction A with
  | arith=>rfl
  | row j t b=>
    by_cases he : j=i
    · subst j
      have e := h t (by simp [oracleTerms])
      cases b <;> simp [Seed.evalWith,e]
    · cases b <;> simp [Seed.evalWith,he]
  | conj a b ia ib=>
    rw [Seed.evalWith,Seed.evalWith,ia hf.1 (fun t ht=>h t (List.mem_append_left _ ht)),
        ib hf.2 (fun t ht=>h t (List.mem_append_right _ ht))]
  | disj a b ia ib=>
    rw [Seed.evalWith,Seed.evalWith,ia hf.1 (fun t ht=>h t (List.mem_append_left _ ht)),
        ib hf.2 (fun t ht=>h t (List.mem_append_right _ ht))]
  | all a ia=>exact False.elim hf
  | ex a ia=>exact False.elim hf

#print axioms matrixOracleAgree
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
