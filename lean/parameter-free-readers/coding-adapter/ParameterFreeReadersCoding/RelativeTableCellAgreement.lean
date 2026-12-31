import ParameterFreeReadersCoding.RelativeTableCell
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom graphRename graphFunctional)
open Candidates (useSequent)
open Candidates.ND (Derives hyp andLeft andRight existsElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def cellTransport (i lt eq : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (r j x y : NTerm) :
    StandardProof B truth [tableCell i lt R r j y,(tableCell i lt R r j x).neg,.arith eq [x,y] false] := by
  let F:=tableCell i lt R (r.rename Nat.succ) (j.rename Nat.succ) (.var 0)
  have d:=StandardProof.equalityTransport (B:=B) (truth:=truth) eq hEq F x y
  have e (t : NTerm) : F.at t=tableCell i lt R r j t:=by
    unfold F Formula.at
    rw [tableCellSubst _ _ _ hR,shiftCancel,shiftCancel]; rfl
  rw [e,e] at d
  exact .weaken (by simp [Sequent.Sub]) d

def relativeCellUnique (parity : PRSource.GraphParity truth) (i lt eq : Nat) (R : Formula)
    (hR : ∀ n∈R.free,n<2)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (r j x y : NTerm) :
    Derives B truth [tableCell i lt R r j x,tableCell i lt R r j y] (.arith eq [x,y] true) := by
  let X:=tableCell i lt R r j x
  let Y:=tableCell i lt R r j y
  let Γ:=[X,Y]
  apply existsElim (hyp List.mem_cons_self : Derives B truth Γ X)
  let r₁:=r.rename Nat.succ
  let j₁:=j.rename Nat.succ
  let x₁:=x.rename Nat.succ
  let y₁:=y.rename Nat.succ
  let F:=Formula.conj (branchValue i lt R r₁ j₁ (.var 0)) (graphAtom pathLookupPR [.var 0,j₁] x₁)
  let Γ₁:=F::Γ.map (Formula.rename Nat.succ)
  change Derives B truth Γ₁ (.arith eq [x₁,y₁] true)
  have hY : Derives B truth Γ₁ (tableCell i lt R r₁ j₁ y₁) := by
    rw [←tableCellRename _ _ _ hR]
    exact hyp (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨Y,by simp [Γ],rfl⟩))
  apply existsElim hY
  let r':=r₁.rename Nat.succ
  let j':=j₁.rename Nat.succ
  let x':=x₁.rename Nat.succ
  let y':=y₁.rename Nat.succ
  let a : NTerm:=.var 1
  let b : NTerm:=.var 0
  let A:=branchValue i lt R r' j' a
  let D:=branchValue i lt R r' j' b
  let L:=graphAtom pathLookupPR [a,j'] x'
  let M:=graphAtom pathLookupPR [b,j'] y'
  let Δ:=Formula.conj D M::(Formula.conj A L)::(Γ.map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)
  unfold Γ₁ F
  simp only [List.map_cons,Formula.rename,branchValueRename _ _ _ hR,graphRename]
  change Derives B truth Δ (.arith eq [x',y'] true)
  have hA : Derives B truth Δ (.conj A L) := hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  have hD : Derives B truth Δ (.conj D M) := hyp List.mem_cons_self
  let E:=Formula.arith eq [a,b] true
  have hEqAB : Derives B truth Δ E := by
    apply useSequent [A,D] (relativeBranchUnique parity i lt eq R hR hLt hEq r' j' a b)
    intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    by_cases he : q=A
    · subst q; exact andLeft hA
    · have e:=hq.resolve_left he; subst q; exact andLeft hD
  let N:=graphAtom pathLookupPR [b,j'] x'
  have hn : Derives B truth Δ N := by
    apply useSequent [L,E] (lookupTransportTable parity eq hEq a b j' x')
    intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    by_cases he : q=L
    · subst q; exact andRight hA
    · have e:=hq.resolve_left he; subst q; exact hEqAB
  apply useSequent [N,M] (graphFunctional parity eq hEq pathLookupPR [b,j'] rfl x' y')
  intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  by_cases he : q=N
  · subst q; exact hn
  · have e:=hq.resolve_left he; subst q; exact andRight hD

/-- Once a canonical column value exists, every late table lookup
implies that exact cell value. Both directions of lookup readback
are actual source derivations. -/
def relativeCellFromLate (parity : PRSource.GraphParity truth) (i lt eq : Nat) (R : Formula)
    (hR : ∀ n∈R.free,n<2) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (r k x j z : NTerm) (Γ : Sequent)
    (total : Derives B truth Γ (tableCellTotal i lt R r j))
    (agree : Derives B truth Γ (tableAgreement i lt R r k x))
    (hj : Derives B truth Γ (.arith lt [j,k.succ] true))
    (lookup : Derives B truth Γ (graphAtom pathLookupPR [x,j] z)) :
    Derives B truth Γ (tableCell i lt R r j z) := by
  let T:=tableCellTotal i lt R r j
  let A:=tableAgreement i lt R r k x
  let H:=Formula.arith lt [j,k.succ] true
  let L:=graphAtom pathLookupPR [x,j] z
  apply useSequent [T,A,H,L] _ (by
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
  apply existsElim (hyp List.mem_cons_self : Derives B truth Δ T)
  rw [tableCellRename _ _ _ hR]
  let r':=r.rename Nat.succ
  let k':=k.rename Nat.succ
  let x':=x.rename Nat.succ
  let j':=j.rename Nat.succ
  let z':=z.rename Nat.succ
  let w : NTerm:=.var 0
  let C:=tableCell i lt R r' j' w
  let A':=tableAgreement i lt R r' k' x'
  let H':=Formula.arith lt [j',k'.succ] true
  let L':=graphAtom pathLookupPR [x',j'] z'
  have hsucc (x : NTerm) : x.succ.rename Nat.succ=(x.rename Nat.succ).succ := by cases x <;> rfl
  have hA : A.rename Nat.succ=A' := by
    unfold A A'; rw [Formula.rename_as_subst,tableAgreementSubst _ _ _ hR]; rfl
  unfold Δ H L
  simp only [List.map_cons,List.map_nil,hA,Formula.rename,graphRename,hsucc]
  let Δ':=[C,T.rename Nat.succ,A',H',L']
  change Derives B truth Δ' (tableCell i lt R r' j' z')
  have hc : Derives B truth Δ' C := hyp List.mem_cons_self
  have ha : Derives B truth Δ' A' := hyp (by simp [Δ'])
  have hh : Derives B truth Δ' H' := hyp (by simp [Δ'])
  let M:=graphAtom pathLookupPR [x',j'] w
  have hm : Derives B truth Δ' M := relativeCellLate i lt R hR r' k' x' j' w Δ' ha hh hc
  let E:=Formula.arith eq [w,z'] true
  have he : Derives B truth Δ' E := by
    apply useSequent [M,L'] (graphFunctional parity eq hEq pathLookupPR [x',j'] rfl w z')
    intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    by_cases e : q=M
    · subst q; exact hm
    · have e':=hq.resolve_left e; subst q; exact hyp (by simp [Δ'])
  apply useSequent [C,E] (cellTransport i lt eq R hR hEq r' j' w z')
  intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  by_cases e:q=C
  · subst q; exact hc
  · have e':=hq.resolve_left e; subst q; exact he

#print axioms relativeCellUnique
#print axioms relativeCellFromLate
end ParameterFreeReaders.Buchholz.ID.ND
