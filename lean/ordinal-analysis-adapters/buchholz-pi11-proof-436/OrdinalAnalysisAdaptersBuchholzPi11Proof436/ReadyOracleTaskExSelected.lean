import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleTaskEx
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyProof
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
open ReadyProof (D S)
variable {B : Bank} {Γ : Sequent} {history : PR 2} {op : PR 3}
def oracleEnvTransportR (oracle : Nat)
    (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (W C : Formula) (u v : NTerm)
    (d : ReadyProof.D B history op Γ (envEvalOracle C oracle W u))
    (h : ReadyProof.D B history op Γ (.arith eqSymbol [u,v] true)) :
    ReadyProof.D B history op Γ (envEvalOracle C oracle W v) :=
  ⟨oracleEnvTransport eqSymbol oracle hEq W C u v d.val h.val,
    by apply oracleEnvTransport_ready <;> first | exact d.property | exact h.property⟩
def taskExSelectedR (parity : GraphParity (runtimeTruth history op)) (oracle : Nat) (W C : Formula)
    (x a e e' : NTerm) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y) :
    ReadyProof.D B history op [taskActiveSpec eqSymbol oracle W (.ex C) e x,.arith eqSymbol [x,a.succ] true,
      graphAtom envConsPR [a,e] e'] (envEvalOracle C oracle W e') := by
  let P:=taskActiveSpec eqSymbol oracle W (.ex C) e x
  let E:=Formula.arith eqSymbol [x,a.succ] true
  let G:=graphAtom envConsPR [a,e] e'
  let Γ:=[P,E,G]
  have hp : ReadyProof.D B history op Γ P:=ReadyProof.hyp List.mem_cons_self
  change ReadyProof.D B history op Γ _
  unfold P taskActiveSpec at hp
  apply ReadyProof.existsElim hp
  let Δ₁:=taskExInner eqSymbol oracle W.shiftParams C (e.rename Nat.succ) (x.rename Nat.succ) (.var 0)::Γ.map (Formula.rename Nat.succ)
  have h₁ : ReadyProof.D B history op Δ₁ (taskExInner eqSymbol oracle W.shiftParams C (e.rename Nat.succ) (x.rename Nat.succ) (.var 0)):=ReadyProof.hyp List.mem_cons_self
  rw [Formula.rename_as_subst,envEvalOracleSubst]
  have shiftW (V : Formula) : V.subst (subLift (NTerm.var ∘ Nat.succ))=V.shiftParams := by
    rw [Formula.shiftParams,Formula.rename_as_subst]
    congr 1
    funext i; cases i <;> rfl
  have w₁ := shiftW W
  rw [w₁,←NTerm.rename_as_subst]
  change ReadyProof.D B history op Δ₁ (envEvalOracle C oracle W.shiftParams (e'.rename Nat.succ))
  unfold taskExInner at h₁
  apply ReadyProof.existsElim h₁
  rw [Formula.rename_as_subst,envEvalOracleSubst]
  have w₂ := shiftW W.shiftParams
  rw [w₂]
  rw [←NTerm.rename_as_subst]
  let W₂:=W.shiftParams.shiftParams
  let x₂:=shiftT2 x
  let a₂:=shiftT2 a
  let e₂:=shiftT2 e
  let v₂:=shiftT2 e'
  let H:=Formula.conj (.arith eqSymbol [x₂,(.var 1 : NTerm).succ] true)
    (.conj (graphAtom envConsPR [.var 1,e₂] (.var 0)) (envEvalOracle C oracle W₂ (.var 0)))
  let Δ:=H::Δ₁.map (Formula.rename Nat.succ)
  change ReadyProof.D B history op Δ (envEvalOracle C oracle W₂ v₂)
  have hH : ReadyProof.D B history op Δ H:=ReadyProof.hyp List.mem_cons_self
  have hA : ReadyProof.D B history op Δ (.arith eqSymbol [x₂,(.var 1 : NTerm).succ] true):=ReadyProof.andLeft hH
  have hB : ReadyProof.D B history op Δ (.arith eqSymbol [x₂,a₂.succ] true):=by
    apply ReadyProof.hyp
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    refine ⟨E.rename Nat.succ,?_,?_⟩
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨E,List.mem_cons_of_mem _ List.mem_cons_self,rfl⟩)
    · cases a <;> rfl
  have hU : ReadyProof.D B history op Δ (graphAtom envConsPR [.var 1,e₂] (.var 0)):=ReadyProof.andLeft (ReadyProof.andRight hH)
  have hV : ReadyProof.D B history op Δ (graphAtom envConsPR [a₂,e₂] v₂):=by
    apply ReadyProof.hyp
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    refine ⟨G.rename Nat.succ,?_,?_⟩
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨G,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),rfl⟩)
    · rw [graphRename,graphRename]
      rfl
  apply oracleEnvTransportR oracle hEq W₂ C (.var 0) v₂ (ReadyProof.andRight (ReadyProof.andRight hH))
  apply ReadyProof.useSequent [.arith eqSymbol [x₂,(.var 1 : NTerm).succ] true,.arith eqSymbol [x₂,a₂.succ] true,
    graphAtom envConsPR [.var 1,e₂] (.var 0),graphAtom envConsPR [a₂,e₂] v₂]
    ⟨taskExEnvEq parity eqSymbol hEq x₂ (.var 1) a₂ e₂ (.var 0) v₂,by apply PRAReady.taskExEnvEq⟩
  intro q hq
  by_cases h:q=.arith eqSymbol [x₂,(.var 1 : NTerm).succ] true
  · subst q; exact hA
  by_cases h':q=.arith eqSymbol [x₂,a₂.succ] true
  · subst q; exact hB
  by_cases h'':q=graphAtom envConsPR [.var 1,e₂] (.var 0)
  · subst q; exact hU
  have he:q=graphAtom envConsPR [a₂,e₂] v₂ := by simpa [h,h',h''] using hq
  subst q; exact hV


#print axioms taskExSelectedR
end ParameterFreeReaders.Buchholz.ID.ND
