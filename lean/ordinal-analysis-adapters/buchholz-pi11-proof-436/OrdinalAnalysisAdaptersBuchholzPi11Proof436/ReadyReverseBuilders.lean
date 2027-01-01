import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleReverseBank
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyTaskBuilders
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleTaskTotal
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.EnvReadbackReady
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
set_option warning.simp.otherHead false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
variable {B : Bank} {history : PR 2} {op : PR 3} {Γ : Sequent} {q : Formula}
attribute [local simp] canonicalTaskAtKey canonicalTaskAtValue
derive_ready_relative canonicalTaskIntro
def withGraphR (parity : GraphParity (runtimeTruth history op)) {n : Nat} (p : PR n) (xs : List NTerm) (hxs : xs.length=n)
    (body : ReadyProof.D B history op (graphBody p xs::Γ.map (Formula.rename Nat.succ)) (q.rename Nat.succ)) :
    ReadyProof.D B history op Γ q :=
  ⟨withGraph parity p xs hxs body.val,by apply withGraph_ready;exact body.property⟩
def dischargeR (as : Sequent) (d : ReadyProof.D B history op (as++Γ) q) (h : ∀ a∈as,ReadyProof.D B history op Γ a) :
    ReadyProof.D B history op Γ q :=
  ⟨discharge as d.val (fun a ha=>(h a ha).val),by apply discharge_ready; exact d.property; intro a ha; exact (h a ha).property⟩
def oracleAllIntroR (C W : Formula) (j : Nat) (e : NTerm)
    (d : ReadyProof.D B history op (graphAtom envConsPR [.var 1,(e.rename Nat.succ).rename Nat.succ] (.var 0)::(Γ.map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)) (envEvalOracle C j W.shiftParams.shiftParams (.var 0))) :
    ReadyProof.D B history op Γ (envEvalOracle (.all C) j W e) :=
  ⟨oracleAllIntro C W j e d.val,by apply PRAReady.oracleAllIntro; exact d.property⟩
def oracleAtomIntroR (parity : GraphParity (runtimeTruth history op))
    (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (W : Formula) (j : Nat) (t e a : NTerm) (b : Bool)
    (hg : ReadyProof.D B history op Γ (graphAtom (envTermPR t) [e] a))
    (hd : ReadyProof.D B history op Γ ((Formula.row j a b).replace j W)) :
    ReadyProof.D B history op Γ (envEvalOracle (.row j t b) j W e) :=
  ⟨oracleAtomIntro parity eqSymbol hEq W j t e a b hg.val hd.val,by apply PRAReady.oracleAtomIntro <;> first | exact hg.property | exact hd.property⟩
def canonicalTaskIntroR (i : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r e k z : NTerm) (tag : Nat)
    (hg : ReadyProof.D B history op Γ (keyGraph tag e k))
    (hc : ReadyProof.D B history op Γ (tableCell i ltSymbol R r k z))
    (ha : ReadyProof.D B history op Γ (active ltSymbol z)) :
    ReadyProof.D B history op Γ (canonicalTask i ltSymbol R r tag e) :=
  ⟨canonicalTaskIntro i ltSymbol R hR r e k z tag hg.val hc.val ha.val,by apply canonicalTaskIntro_ready <;> first | exact hg.property | exact hc.property | exact ha.property⟩
def taskExIntroR (oracle : Nat) (W C : Formula) (e z a e' : NTerm) (Γ : Sequent)
    (hN : ReadyProof.D B history op Γ (.arith eqSymbol [z,a.succ] true))
    (hG : ReadyProof.D B history op Γ (graphAtom envConsPR [a,e] e'))
    (hC : ReadyProof.D B history op Γ (envEvalOracle C oracle W e')) :
    ReadyProof.D B history op Γ (taskActiveSpec eqSymbol oracle W (.ex C) e z) :=
  ⟨taskExIntro eqSymbol oracle W C e z a e' Γ hN.val hG.val hC.val,by apply taskExIntro_ready <;> first | exact hN.property | exact hG.property | exact hC.property⟩
end ParameterFreeReaders.Buchholz.ID.ND
