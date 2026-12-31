import ParameterFreeReadersCoding.RelativePathAgreement
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom graphRename graphBody)
open Candidates (useSequent withGraph)
open Candidates.ND (Derives hyp theoremIn andIntro andLeft andRight allElim existsIntro existsElim impElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- Source-definable branch value, witnessed by any sufficiently
long canonical finite path. Agreement makes the value independent
of the witness length and code, even in a nonstandard model. -/
def branchRecord (i lt : Nat) (R : Formula) (r j x n u : NTerm) : Formula :=
  .conj (pathRecord i lt R n r u)
    (.conj (.arith lt [j,n] true) (graphAtom pathLookupPR [u,j] x))

def branchTail (i lt : Nat) (R : Formula) (r j x n : NTerm) : Formula :=
  .ex (branchRecord i lt R (r.rename Nat.succ) (j.rename Nat.succ) (x.rename Nat.succ) (n.rename Nat.succ) (.var 0))

def branchValue (i lt : Nat) (R : Formula) (r j x : NTerm) : Formula :=
  .ex (branchTail i lt R (r.rename Nat.succ) (j.rename Nat.succ) (x.rename Nat.succ) (.var 0))

def branchTotal (i lt : Nat) (R : Formula) (r j : NTerm) : Formula :=
  .ex (branchValue i lt R (r.rename Nat.succ) (j.rename Nat.succ) (.var 0))

theorem branchRecordSubst (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r j x n u : NTerm) (σ : Nat→NTerm) :
    (branchRecord i lt R r j x n u).subst σ=
      branchRecord i lt R (r.subst σ) (j.subst σ) (x.subst σ) (n.subst σ) (u.subst σ) := by
  simp only [branchRecord,Formula.subst,pathRecordSubst _ _ _ hR,List.map_cons,List.map_nil,graphSubst]

theorem branchTailSubst (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r j x n : NTerm) (σ : Nat→NTerm) :
    (branchTail i lt R r j x n).subst σ=branchTail i lt R (r.subst σ) (j.subst σ) (x.subst σ) (n.subst σ) := by
  simp only [branchTail,Formula.subst,branchRecordSubst _ _ _ hR,renameShiftSub]; rfl

theorem branchValueSubst (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r j x : NTerm) (σ : Nat→NTerm) :
    (branchValue i lt R r j x).subst σ=branchValue i lt R (r.subst σ) (j.subst σ) (x.subst σ) := by
  simp only [branchValue,Formula.subst,branchTailSubst _ _ _ hR,renameShiftSub]; rfl

theorem branchTotalRename (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r j : NTerm) (ρ : Nat→Nat) :
    (branchTotal i lt R r j).rename ρ=branchTotal i lt R (r.rename ρ) (j.rename ρ) := by
  rw [Formula.rename_as_subst]
  simp only [branchTotal,Formula.subst,branchValueSubst _ _ _ hR,renameShiftSub]
  rfl

theorem branchValueRename (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r j x : NTerm) (ρ : Nat→Nat) :
    (branchValue i lt R r j x).rename ρ=branchValue i lt R (r.rename ρ) (j.rename ρ) (x.rename ρ) := by
  rw [Formula.rename_as_subst,branchValueSubst _ _ _ hR]; rfl

theorem branchTailAt (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r j x n : NTerm) :
    (branchTail i lt R (r.rename Nat.succ) (j.rename Nat.succ) (x.rename Nat.succ) (.var 0)).at n=
      branchTail i lt R r j x n := by
  rw [Formula.at,branchTailSubst _ _ _ hR,shiftCancel,shiftCancel,shiftCancel]; rfl

theorem branchValueAt (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r j x : NTerm) :
    (branchValue i lt R (r.rename Nat.succ) (j.rename Nat.succ) (.var 0)).at x=
      branchValue i lt R r j x := by
  rw [Formula.at,branchValueSubst _ _ _ hR,shiftCancel,shiftCancel]; rfl

theorem branchRecordAt (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r j x n u : NTerm) :
    (branchRecord i lt R (r.rename Nat.succ) (j.rename Nat.succ) (x.rename Nat.succ) (n.rename Nat.succ) (.var 0)).at u=
      branchRecord i lt R r j x n u := by
  rw [Formula.at,branchRecordSubst _ _ _ hR,shiftCancel,shiftCancel,shiftCancel,shiftCancel]; rfl

def branchValueIntro (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r j x n u : NTerm) (Γ : Sequent)
    (hP : Derives B truth Γ (pathRecord i lt R n r u))
    (hJ : Derives B truth Γ (.arith lt [j,n] true))
    (hL : Derives B truth Γ (graphAtom pathLookupPR [u,j] x)) :
    Derives B truth Γ (branchValue i lt R r j x) := by
  apply existsIntro n
  rw [branchTailAt _ _ _ hR]
  apply existsIntro u
  rw [branchRecordAt _ _ _ hR]
  exact andIntro hP (andIntro hJ hL)

def relativeBranchTotal (parity : PRSource.GraphParity truth) (i j lt eq : Nat)
    (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hB : B.operator i=relationOperator i R) (hi : i<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (r k : NTerm) :
    Derives B truth [.row i r false] (branchTotal i lt R r k) := by
  let Bad := Formula.row i r false
  let Γ := [Bad]
  have d : Derives B truth Γ (pathExists i lt R k r) :=
    impElim (theoremIn (relativePathTotal parity i j lt eq R hR hB hi hN hj hLt hEq k r)) (hyp List.mem_cons_self)
  apply existsElim d
  rw [branchTotalRename _ _ _ hR]
  let r' := r.rename Nat.succ
  let k' := k.rename Nat.succ
  let u : NTerm := .var 0
  let P := pathRecord i lt R k'.succ r' u
  have hs (t : NTerm) : t.succ.rename Nat.succ=(t.rename Nat.succ).succ := by cases t <;> rfl
  change Derives B truth
    (pathRecord i lt R (k.succ.rename Nat.succ) r' u::Γ.map (Formula.rename Nat.succ))
    (branchTotal i lt R r' k')
  rw [hs]
  let Γ' := P::Γ.map (Formula.rename Nat.succ)
  change Derives B truth Γ' (branchTotal i lt R r' k')
  apply withGraph parity pathLookupPR [u,k'] rfl
  simp only [Γ',List.map_cons,graphBody,branchTotalRename _ _ _ hR]
  unfold P
  rw [pathRecordRename _ _ _ hR,hs]
  let r'' := r'.rename Nat.succ
  let k'' := k'.rename Nat.succ
  let u' : NTerm := .var 1
  let x : NTerm := .var 0
  let P' := pathRecord i lt R k''.succ r'' u'
  let L := graphAtom pathLookupPR [u',k''] x
  let Δ := L::P'::(Γ.map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)
  change Derives B truth Δ (branchTotal i lt R r'' k'')
  apply existsIntro x
  rw [branchValueAt _ _ _ hR]
  exact branchValueIntro i lt R hR r'' k'' x k''.succ u' Δ
    (hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (theoremIn (pathLastLt lt hLt k'')) (hyp List.mem_cons_self)

#print axioms branchValueIntro
#print axioms relativeBranchTotal
end ParameterFreeReaders.Buchholz.ID.ND
