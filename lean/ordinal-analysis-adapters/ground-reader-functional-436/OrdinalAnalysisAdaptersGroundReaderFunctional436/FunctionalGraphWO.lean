import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalGraphMember
import L2Logic.CodedWellOrder
/-! Actual witnesses for the totality, single-value, and legality clauses of the coded stream. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2 L2Logic.CodedOmega
open Aperture.Bridge Aperture.Code Aperture.Batch

def StreamEnv (f : Nat→Nat) (e : DEnvS) : Prop :=
  ∀ i u,e.set 0 (encode i u)=0↔f i=u

theorem streamEnvBody (f : Nat→Nat) (e : DEnvS) (x n : Nat)
    (h : StreamEnv f e) : StreamEnv f (e.withNum x n) := h

def allWitness {Γ p} (w : Pack (.nat::Γ) (shape p).witness) (x : Nat) :
    Pack Γ (shape (.all0 x p)).witness := Pack.abstract [.nat] Γ w

theorem allWitness_valid {Γ p} (w : Pack (.nat::Γ) (shape p).witness) (x : Nat)
    (e : Env Γ) (f : Nat→Nat) (ρ : DEnv Γ) (c : Values (shape (.all0 x p)).counter)
    (h : ∀ i k,holds ((body0 e x).den f (extendD ρ i)) p (w.den f (extendD ρ i)) k) :
    holds (e.den f ρ) (.all0 x p) ((allWitness w x).den f ρ) c := by
  cases c with
  | cons i k =>
    change holds ((e.den f ρ).withNum x i) p
      (Values.call [.nat] (shape p).witness ((Pack.abstract [.nat] Γ w).den f ρ) (.cons i .nil)) k
    erw [Pack.abstract_den]
    exact (body0Exact e x i f ρ) ▸ h i k

def totalWitness {Γ} (e : Env Γ) : Pack Γ (shape totalGraph).witness :=
  let E := body0 e 0
  let a := PositiveReceipt.ex 1 (.app .ask (E.num 0))
    (graphMemberReceipt (body0 E 1) 0 3 (.var 0) (.var 1))
  allWitness (Pack.call [.nat] _ a.bridge.synth (Pack.one a.code)) 0

theorem totalWitness_valid {Γ} (e : Env Γ) (f : Nat→Nat) (ρ : DEnv Γ)
    (h : StreamEnv f (e.den f ρ)) (c : Values (shape totalGraph).counter) :
    holds (e.den f ρ) totalGraph ((totalWitness e).den f ρ) c := by
  unfold totalWitness totalGraph
  apply allWitness_valid
  intro i k
  let E := body0 e 0
  let a := PositiveReceipt.ex 1 (.app .ask (E.num 0))
    (graphMemberReceipt (body0 E 1) 0 3 (.var 0) (.var 1))
  let δ : DEnv (.nat::Γ) := extendD (A:=.nat) ρ i
  have child := graphMemberReceipt_valid (body0 E 1) 0 3 (.var 0) (.var 1) (by decide) (by decide)
  have hn : (.app .ask (E.num 0) : Term (.nat::Γ) .nat).den f δ=f i := by
    change f (E.num 0 |>.den f δ)=f i
    congr 1
  have passes : a.passes f δ := by
    apply PositiveReceipt.ex_pass
    apply child.receiptCorrect
    rw [graphMemberTruth _ _ _ _ _ (by decide) (by decide),body0Exact,hn,body0Exact]
    simpa [DEnvS.withNum,PALogic.Spec.PA.Term.eval] using (h i (f i)).mpr rfl
  change holds (E.den f δ) (.ex0 1 (g 0 1))
    ((Pack.call [.nat] _ a.bridge.synth (Pack.one a.code)).den f δ) k
  erw [Pack.den_call]
  exact (SigmaBridge.ex_valid _ E 1 child.bridgeValid).synthCorrect f δ _ k passes

#print axioms totalWitness_valid
end Ground.Elementary.Functional
