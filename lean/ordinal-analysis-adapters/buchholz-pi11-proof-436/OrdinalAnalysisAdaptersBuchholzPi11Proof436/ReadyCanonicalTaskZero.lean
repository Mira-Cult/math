import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyReverseBankSupply
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option warning.simp.otherHead false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
variable {B : Bank} {history : PR 2} {op : PR 3}
@[local simp] theorem cellKeyAtReady (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r k z : NTerm) :
    (tableCell i lt R (r.rename Nat.succ) (.var 0) (z.rename Nat.succ)).at k=tableCell i lt R r k z := by
  unfold Formula.at
  rw [tableCellSubst _ _ _ hR,shiftCancel,shiftCancel]
  rfl
@[local simp] theorem cellKeyNegAtReady (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r k z : NTerm) :
    (tableCell i lt R (r.rename Nat.succ) (.var 0) (z.rename Nat.succ)).neg.at k=(tableCell i lt R r k z).neg := by
  rw [Formula.at,Formula.neg_subst,←Formula.at,cellKeyAtReady _ _ _ hR]
derive_ready_relative cellKeyTransport
def canonicalTaskZeroR (parity : GraphParity (runtimeTruth history op)) (i : Nat) (R : Formula)
    (hR : ∀ n∈R.free,n<2) (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y)
    (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y) (r e k : NTerm) (tag : Nat)
    (cu : ∀ r k x y,ReadyProof.D B history op [tableCell i ltSymbol R r k x,tableCell i ltSymbol R r k y] (.arith eqSymbol [x,y] true)) :
    ReadyProof.D B history op [keyGraph tag e k,tableCell i ltSymbol R r k (.num 0)]
      (canonicalTask i ltSymbol R r tag e).neg := by
  let G:=keyGraph tag e k
  let Z:=tableCell i ltSymbol R r k (.num 0)
  let C:=canonicalTask i ltSymbol R r tag e
  let Γ:=[G,Z]
  -- Refute the positive existential witness directly.
  let A:=Formula.arith eqSymbol [.num 0,.num 0] false
  have d : ReadyProof.D B history op (C::Γ) A := by
    apply ReadyProof.existsElim (ReadyProof.hyp List.mem_cons_self : ReadyProof.D B history op (C::Γ) C)
    let P:=Formula.conj (keyGraph tag (shiftT2 e) (.var 1))
      (.conj (tableCell i ltSymbol R (shiftT2 r) (.var 1) (.var 0)) (active ltSymbol (.var 0)))
    let Γ₁:=(Formula.ex P)::(C::Γ).map (Formula.rename Nat.succ)
    change ReadyProof.D B history op Γ₁ A
    apply ReadyProof.existsElim (ReadyProof.hyp List.mem_cons_self : ReadyProof.D B history op Γ₁ (.ex P))
    let Δ:=P::Γ₁.map (Formula.rename Nat.succ)
    change ReadyProof.D B history op Δ A
    let r₂:=shiftT2 r
    let e₂:=shiftT2 e
    let k₂:=shiftT2 k
    let G₂:=keyGraph tag e₂ k₂
    let Z₂:=tableCell i ltSymbol R r₂ k₂ (.num 0)
    have hP : ReadyProof.D B history op Δ P:=ReadyProof.hyp List.mem_cons_self
    have hG : ReadyProof.D B history op Δ G₂ := by
      apply ReadyProof.hyp
      apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      refine ⟨G.rename Nat.succ,?_,?_⟩
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨G,List.mem_cons_of_mem _ List.mem_cons_self,rfl⟩)
      · unfold G G₂ keyGraph
        rw [graphRename,graphRename]; rfl
    have hZ : ReadyProof.D B history op Δ Z₂ := by
      apply ReadyProof.hyp
      apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      refine ⟨Z.rename Nat.succ,?_,?_⟩
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨Z,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),rfl⟩)
      · unfold Z Z₂
        rw [tableCellRename _ _ _ hR,tableCellRename _ _ _ hR]; rfl
    let K:=keyGraph tag e₂ (.var 1)
    let E:=Formula.arith eqSymbol [k₂,.var 1] true
    have he : ReadyProof.D B history op Δ E := by
      apply ReadyProof.useSequent [G₂,K] ⟨graphFunctional parity eqSymbol hEq tableKeyPR [.num tag,e₂] rfl k₂ (.var 1),by apply PRAReady.graphFunctional⟩
      intro q h
      by_cases hh:q=G₂
      · subst q; exact hG
      · have he':q=K := by simpa [hh] using h
        subst q; exact ReadyProof.andLeft hP
    let Z₁:=tableCell i ltSymbol R r₂ (.var 1) (.num 0)
    have hz : ReadyProof.D B history op Δ Z₁ := by
      apply ReadyProof.useSequent [Z₂,E] ⟨cellKeyTransport i ltSymbol eqSymbol R hR hEq r₂ k₂ (.var 1) (.num 0),by apply cellKeyTransport_ready⟩
      intro q h
      by_cases hh:q=Z₂
      · subst q; exact hZ
      · have he':q=E := by simpa [hh] using h
        subst q; exact he
    let L:=tableCell i ltSymbol R r₂ (.var 1) (.var 0)
    let Q:=Formula.arith eqSymbol [.var 0,.num 0] true
    have hq : ReadyProof.D B history op Δ Q := by
      apply ReadyProof.useSequent [L,Z₁] (cu r₂ (.var 1) (.var 0) (.num 0))
      intro q h
      by_cases hh:q=L
      · subst q; exact ReadyProof.andLeft (ReadyProof.andRight hP)
      · have he':q=Z₁ := by simpa [hh] using h
        subst q; exact hz
    exact ReadyProof.contradiction (ReadyProof.andRight (ReadyProof.andRight hP))
      (ReadyProof.useSequent [Q] ⟨activeNotZero ltSymbol eqSymbol hLt hEq (.var 0),by apply PRAReady.activeNotZero⟩ (fun q h=>by
        have he':=List.mem_singleton.mp h; subst q; exact hq))
  change ReadyProof.D B history op Γ C.neg
  exact ⟨Candidates.ND.negIntro (q:=A) d.val (numEqProof eqSymbol hEq 0 _),by apply Candidates.ND.negIntro_ready; exact d.property; apply numEqProof_ready⟩


#print axioms canonicalTaskZeroR
end ParameterFreeReaders.Buchholz.ID.ND
