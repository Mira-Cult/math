import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalGraphComp
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2 PALogic.Spec PALogic.PATrace
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.PRA Aperture.PRA.Packed
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws

abbrev slotMod (c i : PA.Term) := PA.Term.add (.num 1) (.mul (.add i (.num 1)) c)

def betaReceipt {Γ} (e : Env Γ) (b c idx out : PA.Term) :
    PositiveReceipt Γ (L2.ofPA (TraceEncoding.betaForm b c idx out)) :=
  let mod:=slotMod c idx
  let n:=bin quotientProgram (term e b) (term e mod)
  (PositiveReceipt.bounded e (L2.ofPA (.lt out mod)) (by trivial)).and
    (PositiveReceipt.ex 11 n (PositiveReceipt.bounded (body0 e 11)
      (L2.ofPA (PA.Form.and (.lt (.var 11) (.succ b)) (.eq b (.add (.mul (.var 11) mod) out))))
      (by trivial)))

theorem betaReceipt_bridge {Γ} (e : Env Γ) (b c idx out : PA.Term) :
    (betaReceipt e b c idx out).bridge.Valid e := by
  unfold betaReceipt
  apply SigmaBridge.and_valid
  · exact (PositiveReceipt.bounded_valid e _ _).bridgeValid
  · exact SigmaBridge.ex_valid _ e 11 (PositiveReceipt.bounded_valid (body0 e 11) _ _).bridgeValid

theorem quotRemNat (b m : Nat) :
    (test quotientProgram b m)*m+b%m=b := by
  have h:=quotRem (M:=Nat) b m
  change test (add (.proj 0) (.proj 1)) (timesM (test quotientProgram b m) m) (test remainder b m)=b at h
  rw [timesMNat,runRem] at h
  unfold test at h
  rw [runAdd] at h
  exact h

theorem betaReceipt_pass {Γ} (e : Env Γ) (b c idx out : PA.Term)
    (hb : 11∉b.vars) (hc : 11∉c.vars) (hi : 11∉idx.vars) (ho : 11∉out.vars)
    (f : Nat→Nat) (ρ : DEnv Γ)
    (h : betaSlot (b.eval (e.den f ρ).num) (c.eval (e.den f ρ).num) (idx.eval (e.den f ρ).num) (out.eval (e.den f ρ).num)) :
    (betaReceipt e b c idx out).passes f ρ := by
  let E:=(e.den f ρ).num
  let mod:=slotMod c idx
  let n:=bin quotientProgram (term e b) (term e mod)
  have em : mod.eval E=1+(idx.eval E+1)*c.eval E:=by simp [mod,PA.Term.eval,PA.Term.num]
  have emPos : 0<mod.eval E:=by rw [em]; omega
  have hs:out.eval E=b.eval E % mod.eval E:=by rw [em]; exact (betaSlot_exact _ _ _ _).mp h
  have nr:n.den f ρ=test quotientProgram (b.eval E) (mod.eval E):=by
    unfold n
    rw [bin_den,term_den,term_den]
  have eq: (n.den f ρ)*mod.eval E+out.eval E=b.eval E:=by
    rw [nr,hs]
    exact quotRemNat _ _
  have low : n.den f ρ < b.eval E+1 := by
    have hh:=Nat.le_mul_of_pos_right (n.den f ρ) emPos
    have hh2 : (n.den f ρ)*mod.eval E≤b.eval E:=eq ▸ Nat.le_add_right _ _
    exact Nat.lt_succ_of_le (Nat.le_trans hh hh2)
  have modFresh :11∉mod.vars:=by simp [mod,PA.Term.vars,PA.Term.num,hc,hi]
  unfold betaReceipt
  apply PositiveReceipt.and_pass
  · apply (PositiveReceipt.bounded_valid e _ _).receiptCorrect
    rw [truth_ofPA]
    change out.eval E<mod.eval E
    rw [hs]
    exact Nat.mod_lt _ emPos
  · apply PositiveReceipt.ex_pass
    apply (PositiveReceipt.bounded_valid (body0 e 11) _ _).receiptCorrect
    rw [truth_ofPA,body0Exact]
    change ¬( (PA.Term.var 11).eval ((e.den f ρ).withNum 11 (n.den f ρ)).num<
      (.succ b : PA.Term).eval ((e.den f ρ).withNum 11 (n.den f ρ)).num→
      ¬b.eval ((e.den f ρ).withNum 11 (n.den f ρ)).num=
       (PA.Term.add (.mul (.var 11) mod) out).eval ((e.den f ρ).withNum 11 (n.den f ρ)).num)
    simp only [PA.Term.eval,DEnvS.withNum,ite_true]
    have evb:=termFresh (e.den f ρ) b 11 (n.den f ρ) hb
    have evo:=termFresh (e.den f ρ) out 11 (n.den f ρ) ho
    have evm:=termFresh (e.den f ρ) mod 11 (n.den f ρ) modFresh
    change ¬(n.den f ρ < b.eval ((e.den f ρ).withNum 11 (n.den f ρ)).num+1→
      ¬b.eval ((e.den f ρ).withNum 11 (n.den f ρ)).num=
      n.den f ρ*mod.eval ((e.den f ρ).withNum 11 (n.den f ρ)).num+out.eval ((e.den f ρ).withNum 11 (n.den f ρ)).num)
    rw [evb,evm,evo]
    exact fun bad=>bad low eq.symm

#print axioms betaReceipt_bridge
#print axioms betaReceipt_pass
end Ground.Elementary.Functional
