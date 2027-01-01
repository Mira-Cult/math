import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyRelativeLate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option warning.simp.otherHead false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
variable {B : Bank} {history : PR 2} {op : PR 3}
@[local simp] theorem cellValueAtReady (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r k z : NTerm) :
    (tableCell i lt R (r.rename Nat.succ) (k.rename Nat.succ) (.var 0)).at z=tableCell i lt R r k z := by
  unfold Formula.at
  rw [tableCellSubst _ _ _ hR,shiftCancel,shiftCancel]
  rfl
@[local simp] theorem cellValueNegAtReady (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r k z : NTerm) :
    (tableCell i lt R (r.rename Nat.succ) (k.rename Nat.succ) (.var 0)).neg.at z=(tableCell i lt R r k z).neg := by
  rw [Formula.at,Formula.neg_subst,←Formula.at,cellValueAtReady _ _ _ hR]
derive_ready_relative cellTransport
def relativeCellUniqueR (parity : PRSource.GraphParity (runtimeTruth history op)) (i : Nat) (R : Formula)
    (hR : ∀ n∈R.free,n<2)
    (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (r j x y : NTerm)
    (bu : ∀ r j a b, ReadyProof.D B history op [branchValue i ltSymbol R r j a,branchValue i ltSymbol R r j b] (.arith eqSymbol [a,b] true)) :
    ReadyProof.D B history op [tableCell i ltSymbol R r j x,tableCell i ltSymbol R r j y] (.arith eqSymbol [x,y] true) := by
  let X:=tableCell i ltSymbol R r j x
  let Y:=tableCell i ltSymbol R r j y
  let Γ:=[X,Y]
  apply ReadyProof.existsElim (ReadyProof.hyp List.mem_cons_self : ReadyProof.D B history op Γ X)
  let r₁:=r.rename Nat.succ
  let j₁:=j.rename Nat.succ
  let x₁:=x.rename Nat.succ
  let y₁:=y.rename Nat.succ
  let F:=Formula.conj (branchValue i ltSymbol R r₁ j₁ (.var 0)) (graphAtom pathLookupPR [.var 0,j₁] x₁)
  let Γ₁:=F::Γ.map (Formula.rename Nat.succ)
  change ReadyProof.D B history op Γ₁ (.arith eqSymbol [x₁,y₁] true)
  have hY : ReadyProof.D B history op Γ₁ (tableCell i ltSymbol R r₁ j₁ y₁) := by
    rw [←tableCellRename _ _ _ hR]
    exact ReadyProof.hyp (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨Y,by simp [Γ],rfl⟩))
  apply ReadyProof.existsElim hY
  let r':=r₁.rename Nat.succ
  let j':=j₁.rename Nat.succ
  let x':=x₁.rename Nat.succ
  let y':=y₁.rename Nat.succ
  let a : NTerm:=.var 1
  let b : NTerm:=.var 0
  let A:=branchValue i ltSymbol R r' j' a
  let D:=branchValue i ltSymbol R r' j' b
  let L:=graphAtom pathLookupPR [a,j'] x'
  let M:=graphAtom pathLookupPR [b,j'] y'
  let Δ:=Formula.conj D M::(Formula.conj A L)::(Γ.map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)
  unfold Γ₁ F
  simp only [List.map_cons,Formula.rename,branchValueRename _ _ _ hR,graphRename]
  change ReadyProof.D B history op Δ (.arith eqSymbol [x',y'] true)
  have hA : ReadyProof.D B history op Δ (.conj A L) := ReadyProof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  have hD : ReadyProof.D B history op Δ (.conj D M) := ReadyProof.hyp List.mem_cons_self
  let E:=Formula.arith eqSymbol [a,b] true
  have hEqAB : ReadyProof.D B history op Δ E := by
    apply ReadyProof.useSequent [A,D] (bu r' j' a b)
    intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    by_cases he : q=A
    · subst q; exact ReadyProof.andLeft hA
    · have e:=hq.resolve_left he; subst q; exact ReadyProof.andLeft hD
  let N:=graphAtom pathLookupPR [b,j'] x'
  have hn : ReadyProof.D B history op Δ N := by
    apply ReadyProof.useSequent [L,E] ⟨lookupTransportTable parity eqSymbol hEq a b j' x',by apply PRAReady.lookupTransportTable⟩
    intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    by_cases he : q=L
    · subst q; exact ReadyProof.andRight hA
    · have e:=hq.resolve_left he; subst q; exact hEqAB
  apply ReadyProof.useSequent [N,M] ⟨graphFunctional parity eqSymbol hEq pathLookupPR [b,j'] rfl x' y',by apply PRAReady.graphFunctional⟩
  intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  by_cases he : q=N
  · subst q; exact hn
  · have e:=hq.resolve_left he; subst q; exact ReadyProof.andRight hD


#print axioms relativeCellUniqueR
end ParameterFreeReaders.Buchholz.ID.ND
