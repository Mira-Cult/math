import OrdinalAnalysisAdaptersBuchholzPi11Proof436.EnvOracleBaseReady
import ParameterFreeReadersCoding.EnvEvalAtomReadback
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
open Lean Meta Elab Tactic
elab "unfold_readiness_builder" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let goal := (← instantiateMVars (← g.getType)).consumeMData
    unless goal.getAppFn.constName? == some ``ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady do throwError "not proof readiness"
    let as := goal.getAppArgs
    let d := as.back!.consumeMData
    let .const f ls := d.getAppFn | throwError "not proof builder"
    let ci ← getConstInfo f
    let some v := ci.value? | throwError "proof opaque"
    let e := (v.instantiateLevelParams ci.levelParams ls).beta d.getAppArgs
    let g' ← g.change (← mkAppM ``ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady #[as[0]!,as[1]!,e])
    replaceMainGoal [g']
namespace ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
open Aperture.Bridge ParameterFreeReaders.Buchholz.ID.ND
open PRSource (graphAtom graphBody graphAt graphRename graphFunctional)
open Candidates (envConsPR)
open Candidates.ND (Derives)
variable {B : Bank} {truth : Nat→List Nat→Bool} {history : PR 2} {op : PR 3}
theorem oracleAllRead (C W : Formula) (j : Nat) (e a y : NTerm) {Γ : Sequent}
    (d : Derives B truth Γ (envEvalOracle (.all C) j W e)) (h : Derives B truth Γ (graphAtom envConsPR [a,e] y))
    (hd : PRAReady history op d) (hh : PRAReady history op h) :
    PRAReady history op (ParameterFreeReaders.Buchholz.ID.ND.oracleAllRead C W j e a y d h) := by
  unfold ParameterFreeReaders.Buchholz.ID.ND.oracleAllRead
  apply Candidates.ND.impElim_ready
  · repeat' first | strip_ready_cast | strip_ready_id | rfl | rw [oracleAllValueAt]
    apply Candidates.ND.allElim_ready
    repeat' first | strip_ready_cast | strip_ready_id | rfl | rw [oracleAllOuterAt]
    apply Candidates.ND.allElim_ready
    repeat' first | exact hd | strip_ready_cast | strip_ready_id | rfl | rw [oracleAllOuter]
  · exact hh

theorem oracleAllIntro (C W : Formula) (j : Nat) (e : NTerm) {Γ : Sequent}
    (d : Derives B truth (graphAtom envConsPR [.var 1,(e.rename Nat.succ).rename Nat.succ] (.var 0)::(Γ.map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)) (envEvalOracle C j W.shiftParams.shiftParams (.var 0)))
    (hd : PRAReady history op d) :
    PRAReady history op (ParameterFreeReaders.Buchholz.ID.ND.oracleAllIntro C W j e d) := by
  unfold ParameterFreeReaders.Buchholz.ID.ND.oracleAllIntro
  repeat' first | strip_ready_cast | strip_ready_id | rfl | rw [oracleAllOuter]
  apply Candidates.ND.allIntro_ready
  apply Candidates.ND.allIntro_ready
  apply Candidates.ND.impIntro_ready
  exact hd

theorem oracleAtomPosIntro (W : Formula) (j : Nat) (t e a : NTerm) {Γ : Sequent}
    (hg : Derives B truth Γ (graphAtom (envTermPR t) [e] a)) (hd : Derives B truth Γ ((Formula.row j a true).replace j W))
    (hgr : PRAReady history op hg) (hdr : PRAReady history op hd) :
    PRAReady history op (ParameterFreeReaders.Buchholz.ID.ND.oracleAtomPosIntro W j t e a hg hd) := by
  unfold ParameterFreeReaders.Buchholz.ID.ND.oracleAtomPosIntro
  repeat' first | strip_ready_cast | strip_ready_id | rfl | rw [oracleAtomPos]
  apply Candidates.ND.existsIntro_ready
  repeat' first | strip_ready_cast | strip_ready_id | rfl | rw [oracleAtomBodyAt]
  apply Candidates.ND.andIntro_ready <;> assumption


#print axioms oracleAllRead
#print axioms oracleAllIntro
#print axioms oracleAtomPosIntro
end ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
