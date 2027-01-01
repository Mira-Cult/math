import OrdinalAnalysisAdaptersBuchholzPi11Proof436.EnvUniversalReady
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
open Aperture.Bridge ParameterFreeReaders.Buchholz.ID.ND
open PRSource (graphAtom graphBody graphAt graphRename graphFunctional)
open Candidates (envConsPR)
open Candidates.ND (Derives)
variable {B : Bank} {truth : Nat→List Nat→Bool} {history : PR 2} {op : PR 3}
theorem oracleAtomPosRead (parity : PRSource.GraphParity truth) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y)
    (W : Formula) (j : Nat) (t e a : NTerm) {Γ : Sequent}
    (hg : Derives B truth Γ (graphAtom (envTermPR t) [e] a))
    (hd : Derives B truth Γ (envEvalOracle (.row j t true) j W e))
    (hgr : PRAReady history op hg) (hdr : PRAReady history op hd) :
    PRAReady history op (ParameterFreeReaders.Buchholz.ID.ND.oracleAtomPosRead parity eqSymbol hEq W j t e a hg hd) := by
  unfold ParameterFreeReaders.Buchholz.ID.ND.oracleAtomPosRead
  apply Candidates.useSequent_ready
  · unfold_readiness_builder
    apply Candidates.ND.existsElim_ready
    · repeat' first | apply Candidates.ND.hyp_ready | strip_ready_cast | strip_ready_id | rfl | rw [oracleAtomPos] | simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_true,true_or,or_false]
    · repeat' first | strip_ready_cast | strip_ready_id | rfl | rw [replaceRenameEnv]
      apply PRAReady.envLiteralTransportReplace
      · apply Candidates.ND.andRight_ready;apply Candidates.ND.hyp_ready
      · apply Candidates.useSequent_ready
        · apply PRAReady.graphFunctional
        · intro q hq
          split
          · subst q;apply Candidates.ND.andLeft_ready;apply Candidates.ND.hyp_ready
          · rename_i hne
            have he' := List.mem_singleton.mp ((List.mem_cons.mp hq).resolve_left hne)
            subst q;apply Candidates.ND.hyp_ready
  · intro q h
    split
    · subst q;exact hgr
    · rename_i hne
      have he' := List.mem_singleton.mp ((List.mem_cons.mp h).resolve_left hne)
      subst q;exact hdr

theorem oracleAtomRead (parity : PRSource.GraphParity truth) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y)
    (W : Formula) (j : Nat) (t e a : NTerm) (b : Bool) {Γ : Sequent}
    (hg : Derives B truth Γ (graphAtom (envTermPR t) [e] a))
    (hd : Derives B truth Γ (envEvalOracle (.row j t b) j W e))
    (hgr : PRAReady history op hg) (hdr : PRAReady history op hd) :
    PRAReady history op (ParameterFreeReaders.Buchholz.ID.ND.oracleAtomRead parity eqSymbol hEq W j t e a b hg hd) := by
  cases b with
  | true=>exact oracleAtomPosRead parity hEq W j t e a hg hd hgr hdr
  | false=>
    unfold ParameterFreeReaders.Buchholz.ID.ND.oracleAtomRead
    repeat' first | strip_ready_cast | strip_ready_id | rfl | rw [replaceNegEnv] | rw [←replaceNegEnv]
    apply Candidates.ND.negIntro_ready
    · apply oracleAtomPosIntro
      · apply Candidates.ND.weaken_ready;exact hgr
      · apply Candidates.ND.hyp_ready
    · apply Candidates.ND.weaken_ready
      repeat' first | exact hdr | strip_ready_cast | strip_ready_id | rfl | rw [oracleAtomNeg]

theorem oracleAtomIntro (parity : PRSource.GraphParity truth) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y)
    (W : Formula) (j : Nat) (t e a : NTerm) (b : Bool) {Γ : Sequent}
    (hg : Derives B truth Γ (graphAtom (envTermPR t) [e] a))
    (hd : Derives B truth Γ ((Formula.row j a b).replace j W))
    (hgr : PRAReady history op hg) (hdr : PRAReady history op hd) :
    PRAReady history op (ParameterFreeReaders.Buchholz.ID.ND.oracleAtomIntro parity eqSymbol hEq W j t e a b hg hd) := by
  cases b with
  | true=>exact oracleAtomPosIntro W j t e a hg hd hgr hdr
  | false=>
    unfold ParameterFreeReaders.Buchholz.ID.ND.oracleAtomIntro
    repeat' first | strip_ready_cast | strip_ready_id | rfl | rw [oracleAtomNeg]
    apply Candidates.ND.negIntro_ready
    · apply oracleAtomPosRead
      · apply Candidates.ND.weaken_ready;exact hgr
      · apply Candidates.ND.hyp_ready
    · apply Candidates.ND.weaken_ready
      repeat' first | exact hdr | strip_ready_cast | strip_ready_id | rfl | rw [replaceNegEnv] | rw [←replaceNegEnv]

#print axioms oracleAtomRead
#print axioms oracleAtomIntro
end ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
