import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyRelativeCellUnique
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
variable {B : Bank} {history : PR 2} {op : PR 3}
def relativeCellFromLateR (parity : PRSource.GraphParity (runtimeTruth history op)) (i : Nat) (R : Formula)
    (hR : ∀ n∈R.free,n<2) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (r k x j z : NTerm) (Γ : Sequent)
    (total : ReadyProof.D B history op Γ (tableCellTotal i ltSymbol R r j))
    (agree : ReadyProof.D B history op Γ (tableAgreement i ltSymbol R r k x))
    (hj : ReadyProof.D B history op Γ (.arith ltSymbol [j,k.succ] true))
    (lookup : ReadyProof.D B history op Γ (graphAtom pathLookupPR [x,j] z)) :
    ReadyProof.D B history op Γ (tableCell i ltSymbol R r j z) := by
  let T:=tableCellTotal i ltSymbol R r j
  let A:=tableAgreement i ltSymbol R r k x
  let H:=Formula.arith ltSymbol [j,k.succ] true
  let L:=graphAtom pathLookupPR [x,j] z
  apply ReadyProof.useSequent [T,A,H,L] _ (by
    intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    by_cases e:q=T
    · subst q; exact total
    · have h:=hq.resolve_left e
      by_cases e':q=A
      · subst q; exact agree
      · have h':=h.resolve_left e'
        by_cases e'':q=H
        · subst q; exact hj
        · have m:=h'.resolve_left e''; subst q; exact lookup)
  let Δ:=[T,A,H,L]
  apply ReadyProof.existsElim (ReadyProof.hyp List.mem_cons_self : ReadyProof.D B history op Δ T)
  rw [tableCellRename _ _ _ hR]
  let r':=r.rename Nat.succ
  let k':=k.rename Nat.succ
  let x':=x.rename Nat.succ
  let j':=j.rename Nat.succ
  let z':=z.rename Nat.succ
  let w : NTerm:=.var 0
  let C:=tableCell i ltSymbol R r' j' w
  let A':=tableAgreement i ltSymbol R r' k' x'
  let H':=Formula.arith ltSymbol [j',k'.succ] true
  let L':=graphAtom pathLookupPR [x',j'] z'
  have hsucc (x : NTerm) : x.succ.rename Nat.succ=(x.rename Nat.succ).succ := by cases x <;> rfl
  have hA : A.rename Nat.succ=A' := by
    unfold A A'; rw [Formula.rename_as_subst,tableAgreementSubst _ _ _ hR]; rfl
  unfold Δ H L
  simp only [List.map_cons,List.map_nil,hA,Formula.rename,graphRename,hsucc]
  let Δ':=[C,T.rename Nat.succ,A',H',L']
  change ReadyProof.D B history op Δ' (tableCell i ltSymbol R r' j' z')
  have hc : ReadyProof.D B history op Δ' C := ReadyProof.hyp List.mem_cons_self
  have ha : ReadyProof.D B history op Δ' A' := ReadyProof.hyp (by simp [Δ'])
  have hh : ReadyProof.D B history op Δ' H' := ReadyProof.hyp (by simp [Δ'])
  let M:=graphAtom pathLookupPR [x',j'] w
  have hm : ReadyProof.D B history op Δ' M := relativeCellLateR i R hR r' k' x' j' w Δ' ha hh hc
  let E:=Formula.arith eqSymbol [w,z'] true
  have he : ReadyProof.D B history op Δ' E := by
    apply ReadyProof.useSequent [M,L'] ⟨graphFunctional parity eqSymbol hEq pathLookupPR [x',j'] rfl w z',by apply PRAReady.graphFunctional⟩
    intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    by_cases e : q=M
    · subst q; exact hm
    · have e':=hq.resolve_left e; subst q; exact ReadyProof.hyp (by simp [Δ'])
  apply ReadyProof.useSequent [C,E] ⟨cellTransport i ltSymbol eqSymbol R hR hEq r' j' w z',by apply cellTransport_ready⟩
  intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  by_cases e:q=C
  · subst q; exact hc
  · have e':=hq.resolve_left e; subst q; exact he


#print axioms relativeCellFromLateR
end ParameterFreeReaders.Buchholz.ID.ND
