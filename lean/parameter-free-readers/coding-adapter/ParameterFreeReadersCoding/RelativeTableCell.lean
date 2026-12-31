import ParameterFreeReadersCoding.RelativeTableInvariant
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom graphRename graphBody graphFunctional)
open ParameterFreeReaders.PackedWords (lengthPR)
open Candidates (useSequent withGraph)
open Candidates.ND (Derives hyp theoremIn andIntro andLeft andRight existsElim existsIntro impElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- The definitive entry at index j is read at canonical stage j.
Every sufficiently late stage agrees with this source formula. -/
def tableCell (i lt : Nat) (R : Formula) (r j z : NTerm) : Formula :=
  .ex (.conj (branchValue i lt R (r.rename Nat.succ) (j.rename Nat.succ) (.var 0))
    (graphAtom pathLookupPR [.var 0,j.rename Nat.succ] (z.rename Nat.succ)))

def tableCellTotal (i lt : Nat) (R : Formula) (r j : NTerm) : Formula :=
  .ex (tableCell i lt R (r.rename Nat.succ) (j.rename Nat.succ) (.var 0))

theorem tableCellSubst (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (r j z : NTerm) (σ : Nat→NTerm) :
    (tableCell i lt R r j z).subst σ=tableCell i lt R (r.subst σ) (j.subst σ) (z.subst σ) := by
  simp only [tableCell,Formula.subst,branchValueSubst _ _ _ hR,graphSubst,List.map_cons,List.map_nil,renameShiftSub]
  rfl

theorem tableCellRename (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (r j z : NTerm) (ρ : Nat→Nat) :
    (tableCell i lt R r j z).rename ρ=tableCell i lt R (r.rename ρ) (j.rename ρ) (z.rename ρ) := by
  rw [Formula.rename_as_subst,tableCellSubst _ _ _ hR]; rfl

theorem tableCellTotalRename (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (r j : NTerm) (ρ : Nat→Nat) :
    (tableCellTotal i lt R r j).rename ρ=tableCellTotal i lt R (r.rename ρ) (j.rename ρ) := by
  rw [Formula.rename_as_subst]
  simp only [tableCellTotal,Formula.subst,tableCellSubst _ _ _ hR,renameShiftSub]
  rfl

theorem tableCellAt (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (r j z x : NTerm) :
    (Formula.conj (branchValue i lt R (r.rename Nat.succ) (j.rename Nat.succ) (.var 0))
      (graphAtom pathLookupPR [.var 0,j.rename Nat.succ] (z.rename Nat.succ))).at x=
      .conj (branchValue i lt R r j x) (graphAtom pathLookupPR [x,j] z) := by
  simp only [Formula.at,Formula.subst,branchValueSubst _ _ _ hR,graphSubst,List.map_cons,List.map_nil,shiftCancel]
  rfl

def tableCellIntro (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r j z x : NTerm) (Γ : Sequent)
    (hv : Derives B truth Γ (branchValue i lt R r j x))
    (hz : Derives B truth Γ (graphAtom pathLookupPR [x,j] z)) :
    Derives B truth Γ (tableCell i lt R r j z) := by
  unfold tableCell
  apply existsIntro x
  rw [tableCellAt _ _ _ hR]
  exact andIntro hv hz

def relativeCellTotal (parity : PRSource.GraphParity truth) (i j lt eq : Nat) (R : Formula)
    (hR : ∀ n∈R.free,n<2)
    (hB : B.operator i=relationOperator i R) (hi : i<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (r k : NTerm) :
    Derives B truth [.row i r false] (tableCellTotal i lt R r k) := by
  apply existsElim (relativeBranchTotal parity i j lt eq R hR hB hi hN hj hLt hEq r k)
  rw [tableCellTotalRename _ _ _ hR]
  let r':=r.rename Nat.succ
  let k':=k.rename Nat.succ
  let V:=branchValue i lt R r' k' (.var 0)
  let Γ:=[V,.row i r' false]
  change Derives B truth Γ (tableCellTotal i lt R r' k')
  apply withGraph parity pathLookupPR [.var 0,k'] rfl
  simp only [Γ,List.map_cons,List.map_nil,graphBody,tableCellTotalRename _ _ _ hR]
  unfold V
  rw [branchValueRename _ _ _ hR]
  let r'' := r'.rename Nat.succ
  let k'' := k'.rename Nat.succ
  let V' := branchValue i lt R r'' k'' (.var 1)
  let G:=graphAtom pathLookupPR [.var 1,k''] (.var 0)
  let Δ:=[G,V',.row i r'' false]
  change Derives B truth Δ (tableCellTotal i lt R r'' k'')
  unfold tableCellTotal
  apply existsIntro (.var 0)
  rw [Formula.at,tableCellSubst _ _ _ hR,shiftCancel,shiftCancel]
  exact tableCellIntro i lt R hR r'' k'' (.var 0) (.var 1) Δ
    (hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (hyp List.mem_cons_self)

def relativeCellLate (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (r k x j z : NTerm) (Γ : Sequent)
    (d : Derives B truth Γ (tableAgreement i lt R r k x))
    (hj : Derives B truth Γ (.arith lt [j,k.succ] true))
    (cell : Derives B truth Γ (tableCell i lt R r j z)) :
    Derives B truth Γ (graphAtom pathLookupPR [x,j] z) := by
  -- Use explicit proof-data hypotheses rather than assume an
  -- unproved proof-renaming operation on an arbitrary context.
  apply useSequent [tableAgreement i lt R r k x,.arith lt [j,k.succ] true,tableCell i lt R r j z] _ (by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    by_cases e : q=tableAgreement i lt R r k x
    · subst q; exact d
    · have h:=hq.resolve_left e
      by_cases e' : q=.arith lt [j,k.succ] true
      · subst q; exact hj
      · have he:=h.resolve_left e'; subst q; exact cell)
  let A:=tableAgreement i lt R r k x
  let H:=Formula.arith lt [j,k.succ] true
  let C:=tableCell i lt R r j z
  let Δ:=[A,H,C]
  apply existsElim (hyp (by simp [Δ]) : Derives B truth Δ C)
  rw [graphRename]
  let r':=r.rename Nat.succ
  let k':=k.rename Nat.succ
  let x':=x.rename Nat.succ
  let j':=j.rename Nat.succ
  let z':=z.rename Nat.succ
  let y : NTerm:=.var 0
  have hsucc (x : NTerm) : x.succ.rename Nat.succ=(x.rename Nat.succ).succ := by cases x <;> rfl
  have hA : A.rename Nat.succ=tableAgreement i lt R r' k' x' := by
    unfold A; rw [Formula.rename_as_subst,tableAgreementSubst _ _ _ hR]; rfl
  unfold Δ H
  simp only [List.map_cons,List.map_nil,hA,Formula.rename,hsucc]
  let V:=branchValue i lt R r' j' y
  let L:=graphAtom pathLookupPR [y,j'] z'
  let Δ':=[Formula.conj V L,tableAgreement i lt R r' k' x',.arith lt [j',k'.succ] true,C.rename Nat.succ]
  change Derives B truth Δ' (graphAtom pathLookupPR [x',j'] z')
  have hv : Derives B truth Δ' (.conj V L) := hyp List.mem_cons_self
  exact tableAgreeElim i lt R hR r' k' x' j' y z' Δ'
    (hyp (by simp [Δ'])) (hyp (by simp [Δ'])) (andLeft hv) (andRight hv)

#print axioms relativeCellTotal
#print axioms relativeCellLate
end ParameterFreeReaders.Buchholz.ID.ND
