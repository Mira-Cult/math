import OrdinalAnalysisAdaptersBuchholzPi11Proof436.EnvExOracleReady
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric
open Candidates (PRAReady eqSymbol)
variable {B : Bank} {truth : Nat→List Nat→Bool} {history : PR 2} {op : PR 3}
theorem envEvalOracleEquiv_ready (parity : PRSource.GraphParity truth) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y)
    (F : Formula) (j : Nat) (e : NTerm) (σ : Nat→NTerm) (W : Formula) :
    (envEvalOracleEquiv (B:=B) parity eqSymbol hEq F j e σ W).ready history op := by
  induction F generalizing e σ W with
  | arith s args b =>
    unfold envEvalOracleEquiv
    apply envBindOracleEquiv_ready
  | row i t b =>
    unfold envEvalOracleEquiv
    apply LookupEquiv.readyCast <;> first
    | rfl
    | (simp only [Formula.free,Formula.subst,envEvalOracle,envEval,List.flatMap_cons,List.flatMap_nil,List.append_nil,EnvLiteral.form,List.nil_append,List.map_cons,List.map_nil,List.headD_cons];done)
    | exact envBindOracleEquiv_ready parity hEq (.row i) b j W [t] e [] σ
  | conj P Q ihP ihQ =>
    unfold envEvalOracleEquiv
    apply LookupEquiv.conj_ready
    · exact ihP _ _ _
    · exact ihQ _ _ _
  | disj P Q ihP ihQ =>
    unfold envEvalOracleEquiv
    apply LookupEquiv.disj_ready
    · exact ihP _ _ _
    · exact ihQ _ _ _
  | ex P ih =>
    unfold envEvalOracleEquiv
    apply envExOracleEquiv_ready
    intro e σ W; exact ih e σ W
  | all P ih =>
    unfold envEvalOracleEquiv
    apply LookupEquiv.readyCast
    · simp only [Formula.free,Formula.free_neg]
    · rfl
    · rfl
    · simp only [Formula.free,Formula.free_neg,oracleAfterSubstNeg,envEvalOracleNeg,Formula.neg,Formula.neg_neg]
    · simp only [Formula.free,Formula.free_neg,oracleAfterSubstNeg,envEvalOracleNeg,Formula.neg,Formula.neg_neg]
    · apply LookupEquiv.neg_ready
      apply envExOracleEquiv_ready
      intro e σ W
      repeat' first | apply LookupEquiv.readyCast | rfl | (simp only [Formula.free_neg,oracleAfterSubstNeg,envEvalOracleNeg,Formula.neg,Formula.neg_neg];done) | apply LookupEquiv.neg_ready | exact ih _ _ _

end ParameterFreeReaders.Buchholz.ID.ND
namespace ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
open Aperture.Bridge ParameterFreeReaders.Buchholz.ID.ND
variable {B : Bank} {truth : Nat→List Nat→Bool} {history : PR 2} {op : PR 3}
theorem envEvalOracleFrom (parity : PRSource.GraphParity truth) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y)
    (F : Formula) (j : Nat) (e : NTerm) (σ : Nat→NTerm) (W : Formula) {Γ : Sequent}
    (d : Candidates.ND.Derives B truth Γ ((F.subst σ).replace j W))
    (hr : ∀ i∈F.free,Candidates.ND.Derives B truth Γ (lookup e σ i))
    (hd : PRAReady history op d) (hrr : ∀ i hi,PRAReady history op (hr i hi)) :
    PRAReady history op (ParameterFreeReaders.Buchholz.ID.ND.envEvalOracleFrom parity eqSymbol hEq F j e σ W d hr) := by
  unfold ParameterFreeReaders.Buchholz.ID.ND.envEvalOracleFrom
  exact LookupEquiv.applyForward_ready _ (envEvalOracleEquiv_ready parity hEq F j e σ W) d hr hd hrr

theorem envEvalOracleTo (parity : PRSource.GraphParity truth) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y)
    (F : Formula) (j : Nat) (e : NTerm) (σ : Nat→NTerm) (W : Formula) {Γ : Sequent}
    (d : Candidates.ND.Derives B truth Γ (envEvalOracle F j W e))
    (hr : ∀ i∈F.free,Candidates.ND.Derives B truth Γ (lookup e σ i))
    (hd : PRAReady history op d) (hrr : ∀ i hi,PRAReady history op (hr i hi)) :
    PRAReady history op (ParameterFreeReaders.Buchholz.ID.ND.envEvalOracleTo parity eqSymbol hEq F j e σ W d hr) := by
  unfold ParameterFreeReaders.Buchholz.ID.ND.envEvalOracleTo
  exact LookupEquiv.applyBackward_ready _ (envEvalOracleEquiv_ready parity hEq F j e σ W) d hr hd hrr
#print axioms envEvalOracleFrom
#print axioms envEvalOracleTo
end ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
