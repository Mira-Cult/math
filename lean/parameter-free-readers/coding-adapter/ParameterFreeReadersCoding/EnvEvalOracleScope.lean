import ParameterFreeReadersCoding.EnvEvalScope
import ParameterFreeReadersCoding.EnvEvalOracleEquivalence
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID

/-- Replacing a unary row by a formula with ambient parameters introduces
only those ambient parameters (one slot below their template indices). -/
theorem Formula.replaceFreeEnv (F W : Formula) (j : Nat) {n : Nat}
    (h : n∈(F.replace j W).free) : n∈F.free ∨ n+1∈W.free := by
  induction F generalizing W n with
  | arith => exact Or.inl h
  | row i t b =>
    by_cases hi : i=j
    · have hh : n∈(W.at t).free := by
        cases b <;> simpa [Formula.replace,hi,Formula.free_neg] using h
      obtain ⟨k,hk,hu⟩ := W.free_subst (argSub t) hh
      cases k with
      | zero => exact Or.inl hu
      | succ k =>
        have hkn : n=k := by simpa [argSub,NTerm.free,eq_comm] using hu
        exact Or.inr (by simpa [hkn] using hk)
    · exact Or.inl (by simpa [Formula.replace,hi] using h)
  | conj P Q ip iq | disj P Q ip iq =>
    rcases List.mem_append.mp h with hp|hq
    · rcases ip W hp with h|h
      · exact Or.inl (List.mem_append.mpr (Or.inl h))
      · exact Or.inr h
    · rcases iq W hq with h|h
      · exact Or.inl (List.mem_append.mpr (Or.inr h))
      · exact Or.inr h
  | all P ih | ex P ih =>
    have hh : n+1∈(P.replace j (W.rename (renLift Nat.succ))).free := mem_bindFree.mp h
    rcases ih (W.rename (renLift Nat.succ)) hh with hp|hw
    · exact Or.inl (mem_bindFree.mpr hp)
    · obtain ⟨k,hk,he⟩ := W.free_rename (renLift Nat.succ) hw
      cases k with
      | zero => simp [renLift] at he
      | succ k =>
        have hkn : k=n := by simp [renLift] at he; omega
        exact Or.inr (by simpa [hkn] using hk)

namespace ND

theorem envEvalOracleFree (F W : Formula) (j : Nat) (e : NTerm) {n : Nat}
    (h : n∈(envEvalOracle F j W e).free) : n∈e.free ∨ n+1∈W.free :=
  (Formula.replaceFreeEnv (envEval F e) W j h).imp_left (envEvalFree F e)

theorem envEvalOracleUnary (F W : Formula) (j : Nat) (hW : ∀ n∈W.free,n=0) :
    ∀ n∈(envEvalOracle F j W (.var 0)).free,n=0 := by
  intro n hn
  rcases envEvalOracleFree F W j (.var 0) hn with h|h
  · simpa [NTerm.free] using h
  · have h0 := hW _ h
    omega

#print axioms Formula.replaceFreeEnv
#print axioms envEvalOracleFree
#print axioms envEvalOracleUnary
end ND
end ParameterFreeReaders.Buchholz.ID
