import OrdinalAnalysisAdaptersReflectionProgression436.TotalityReflection

/-! Exact syntax closure of the literal reflection progression. -/
set_option autoImplicit false
namespace OrdinalProperties.Goodstein.Coded.ReflectionIteration
open PALogic.Spec.PA PALogic.PRRepresentation PALogic.PAControls PALogic.PATrace
open Aperture.Bridge

theorem verifierScope (p : Form) (d : PR 3) {v : Nat}
    (h : v ∈ (compile (verifier p d) (v2 (.var 0) (.var 1)) (.num 1)).freeVars) :
    v = 0 ∨ v = 1 := by
  rcases compile_scope _ _ _ _ h with q | ⟨i,q⟩
  · simp [vars_num] at q
  · revert q
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun z=>Fin.elim0 z) j) i
    · intro q; change v ∈ [0] at q; exact .inl (by simpa using q)
    · intro q; change v ∈ [1] at q; exact .inr (by simpa using q)

theorem evaluatorScope (d : PR 3) {v : Nat}
    (h : v ∈ (compile d (v3 (.var 0) (.var 2) (.var 3)) (.num 1)).freeVars) :
    v = 0 ∨ v = 2 ∨ v = 3 := by
  rcases compile_scope _ _ _ _ h with q | ⟨i,q⟩
  · simp [vars_num] at q
  · revert q
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun l=>Fin.cases ?_ (fun z=>Fin.elim0 z) l) j) i
    · intro q; change v ∈ [0] at q; exact .inl (by simpa using q)
    · intro q; change v ∈ [2] at q; exact .inr (.inl (by simpa using q))
    · intro q; change v ∈ [3] at q; exact .inr (.inr (by simpa using q))

theorem reflectionClosed (p : Form) (d : PR 3) :
    (reflectionPA p d).freeVars = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v h
  simp only [reflectionPA,Form.ex,Form.freeVars,List.mem_filter,bne_iff_ne,List.mem_append] at h
  rcases h with ⟨⟨q,h1⟩,h0⟩
  rcases q with q | ⟨⟨q,h3⟩,h2⟩
  · rcases verifierScope p d q with q|q
    · exact h0 q
    · exact h1 q
  · rcases evaluatorScope d q with q|q|q
    · exact h0 q
    · exact h2 q
    · exact h3 q

theorem stageClosed (d : PR 3) (n : Nat) : (stage d n).freeVars = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [stage,Form.and,Form.freeVars,ih,reflectionClosed]

#print axioms reflectionClosed
#print axioms stageClosed
end OrdinalProperties.Goodstein.Coded.ReflectionIteration
