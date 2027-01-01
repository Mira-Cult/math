import OrdinalAnalysisAdaptersBuchholzPi11Proof436.EnvOracleBaseReady
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric
open PRSource (graphAtom graphBody graphAt graphFunctional NTerm.shiftAt)
open Candidates (PRAReady)
open Candidates.ND (Derives)
variable {B : Bank} {truth : Nat→List Nat→Bool} {history : PR 2} {op : PR 3}

theorem envBindOracleTrue_ready (parity : PRSource.GraphParity truth) (hEq : ∀ x y,truth Candidates.eqSymbol [x,y]=true ↔ x=y)
    (l : EnvLiteral) (j : Nat) (W : Formula) (ts : List NTerm) (e : NTerm) (acc : List NTerm) (σ : Nat→NTerm) :
    (envBindOracleTrue (B:=B) parity Candidates.eqSymbol hEq l j W ts e acc σ).ready history op := by
  induction ts generalizing W e acc σ with
  | nil=>
    unfold envBindOracleTrue
    apply LookupEquiv.readyCast (by rfl) (by rfl) (by rfl) (by simp) (by rfl)
    apply LookupEquiv.refl_ready
  | cons t ts ih=>
    constructor
    · unfold envBindOracleTrue
      apply Candidates.ND.existsIntro_ready
      repeat' first | strip_ready_cast | strip_ready_id | rfl | rw [graphAt] | rw [replaceAtEnv] | rw [envBindAt]
      apply Candidates.ND.andIntro_ready
      · apply PRAReady.envTermFrom
        intro i hi
        apply Candidates.ND.hyp_ready
      · apply LookupEquiv.applyForward_ready
        · exact ih _ _ _ _
        · repeat' first | strip_ready_cast | strip_ready_id | apply Candidates.ND.hyp_ready | rfl | simp only [List.map_cons,List.append_assoc,List.singleton_append]
        · intro i hi;apply Candidates.ND.hyp_ready
    · unfold envBindOracleTrue
      apply Candidates.ND.existsElim_ready
      · apply Candidates.ND.hyp_ready
      · repeat' first | strip_ready_cast | strip_ready_id | rfl | rw [replaceRenameEnv] | rw [EnvLiteral.formRename] | simp only [List.map_append,List.map_cons,List.map_map,Function.comp_def,NTerm.subst_rename,List.append_assoc,List.singleton_append]
        apply PRAReady.envLiteralTransportReplace
        · apply LookupEquiv.applyBackward_ready
          · exact ih _ _ _ _
          · apply Candidates.ND.andRight_ready;apply Candidates.ND.hyp_ready
          · intro i hi;apply Candidates.ND.hyp_ready
        · apply Candidates.useSequent_ready
          · apply PRAReady.graphFunctional
          · intro q hq
            split
            · subst q;apply Candidates.ND.andLeft_ready;apply Candidates.ND.hyp_ready
            · rename_i hne
              have he:=List.mem_singleton.mp ((List.mem_cons.mp hq).resolve_left hne)
              subst q
              apply PRAReady.envTermFrom
              intro i hi;apply Candidates.ND.hyp_ready

theorem envBindOracleEquiv_ready (parity : PRSource.GraphParity truth) (hEq : ∀ x y,truth Candidates.eqSymbol [x,y]=true ↔ x=y)
    (l : EnvLiteral) (b : Bool) (j : Nat) (W : Formula) (ts : List NTerm) (e : NTerm) (acc : List NTerm) (σ : Nat→NTerm) :
    (envBindOracleEquiv (B:=B) parity Candidates.eqSymbol hEq l b j W ts e acc σ).ready history op := by
  cases b with
  | true=>exact envBindOracleTrue_ready parity hEq l j W ts e acc σ
  | false=>
    unfold envBindOracleEquiv
    apply LookupEquiv.readyCast (by rfl) (by rfl) (by rfl)
    · rw [←replaceNegEnv,EnvLiteral.formNeg]; rfl
    · rw [←replaceNegEnv,envBindNeg];rfl
    · apply LookupEquiv.neg_ready
      apply envBindOracleTrue_ready
#print axioms envBindOracleEquiv_ready
end ParameterFreeReaders.Buchholz.ID.ND
