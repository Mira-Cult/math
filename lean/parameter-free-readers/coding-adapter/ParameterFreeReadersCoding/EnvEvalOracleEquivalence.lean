import ParameterFreeReadersCoding.EnvEvalOracleQuantifiers
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric
variable {B : Bank} {truth : Nat→List Nat→Bool}

theorem envEvalOracleNeg (F : Formula) (j : Nat) (W : Formula) (e : NTerm) :
    (envEvalOracle F j W e).neg=envEvalOracle F.neg j W e := by
  unfold envEvalOracle
  rw [←replaceNegEnv,envEvalNeg]

theorem oracleAfterSubstNeg (F : Formula) (j : Nat) (W : Formula) (σ : Nat→NTerm) :
    ((F.subst σ).replace j W).neg=(F.neg.subst σ).replace j W := by
  rw [←replaceNegEnv,Formula.neg_subst]

/-- Exact external-oracle environment readback for every fixed NNF
formula. First substitute the concrete numerical assignment into F,
then replace its distinguished row by the *ambient* external formula
W. This is not (F.replace j W).subst σ, which would erroneously also
substitute W's free parameters. The equivalence consists of two actual
finite ordinary-ID proof derivations under the original free-variable
lookup roster. -/
noncomputable def envEvalOracleEquiv (parity : PRSource.GraphParity truth) (eq : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (F : Formula) (j : Nat) (e : NTerm) (σ : Nat→NTerm) (W : Formula) :
    LookupEquiv B truth F.free e σ ((F.subst σ).replace j W) (envEvalOracle F j W e) := by
  induction F generalizing e σ W with
  | arith s args b=>
    exact envBindOracleEquiv parity eq hEq (.arith s) b j W args e [] σ
  | row i t b=>
    simpa only [Formula.free,Formula.subst,envEvalOracle,envEval,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      EnvLiteral.form,List.nil_append,List.map_cons,List.map_nil,List.headD_cons] using
      envBindOracleEquiv (B:=B) parity eq hEq (.row i) b j W [t] e [] σ
  | conj P Q ihP ihQ=>exact (ihP e σ W).conj (ihQ e σ W)
  | disj P Q ihP ihQ=>exact (ihP e σ W).disj (ihQ e σ W)
  | ex P ih=>exact envExOracleEquiv parity P j ih e σ W
  | all P ih=>
    have hNeg (e : NTerm) (σ : Nat→NTerm) (W : Formula) :
        LookupEquiv B truth P.neg.free e σ ((P.neg.subst σ).replace j W) (envEvalOracle P.neg j W e) := by
      simpa only [Formula.free_neg,oracleAfterSubstNeg,envEvalOracleNeg] using (ih e σ W).neg
    have h := (envExOracleEquiv parity P.neg j hNeg e σ W).neg
    simpa only [Formula.free,Formula.free_neg,oracleAfterSubstNeg,envEvalOracleNeg,Formula.neg,Formula.neg_neg] using h

noncomputable def envEvalOracleFrom (parity : PRSource.GraphParity truth) (eq : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (F : Formula) (j : Nat) (e : NTerm) (σ : Nat→NTerm) (W : Formula)
    {Γ : Sequent} (d : Candidates.ND.Derives B truth Γ ((F.subst σ).replace j W))
    (hr : ∀ i∈F.free,Candidates.ND.Derives B truth Γ (lookup e σ i)) :
    Candidates.ND.Derives B truth Γ (envEvalOracle F j W e) :=
  (envEvalOracleEquiv parity eq hEq F j e σ W).applyForward d hr

noncomputable def envEvalOracleTo (parity : PRSource.GraphParity truth) (eq : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (F : Formula) (j : Nat) (e : NTerm) (σ : Nat→NTerm) (W : Formula)
    {Γ : Sequent} (d : Candidates.ND.Derives B truth Γ (envEvalOracle F j W e))
    (hr : ∀ i∈F.free,Candidates.ND.Derives B truth Γ (lookup e σ i)) :
    Candidates.ND.Derives B truth Γ ((F.subst σ).replace j W) :=
  (envEvalOracleEquiv parity eq hEq F j e σ W).applyBackward d hr

#print axioms envEvalOracleEquiv
#print axioms envEvalOracleFrom
#print axioms envEvalOracleTo
end ParameterFreeReaders.Buchholz.ID.ND
