import ParameterFreeReadersCoding.RelativeBranchWitnessInvariant
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom graphRename)
open ParameterFreeReaders.PackedWords (lengthPR)
open Candidates (useSequent)
open Candidates.ND (Derives hyp theoremIn allIntro allElim impIntro impElim imp)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- A formula fixed by the substitution erasing all names >=n has
only the expected n free numerical slots. No ad hoc syntax scan. -/
theorem formulaBoundBySubst (F : Formula) (n : Nat)
    (h : F.subst (fun j=>if j<n then .var j else .num 0)=F) :
    ∀ j∈F.free,j<n := by
  intro j hj
  rw [←h] at hj
  obtain ⟨k,_,hk⟩:=Formula.free_subst _ _ hj
  by_cases hk' : k<n
  · simp [hk',NTerm.free] at hk
    omega
  · simp [hk',NTerm.free] at hk

def appendRel (u v : NTerm) : Formula :=
  .ex (graphAtom pathExtendPR [u.rename Nat.succ,.var 0] (v.rename Nat.succ))

theorem appendRelSubst (u v : NTerm) (σ : Nat→NTerm) :
    (appendRel u v).subst σ=appendRel (u.subst σ) (v.subst σ) := by
  simp only [appendRel,Formula.subst,graphSubst,List.map_cons,List.map_nil,renameShiftSub]
  rfl

theorem appendRelRename (u v : NTerm) (ρ : Nat→Nat) :
    (appendRel u v).rename ρ=appendRel (u.rename ρ) (v.rename ρ) := by
  rw [Formula.rename_as_subst,appendRelSubst]; rfl

def tableValueAgreement (i lt : Nat) (R : Formula) (r x j : NTerm) : Formula :=
  .all (.all (imp (branchValue i lt R (shiftT2 r) (shiftT2 j) (.var 1))
    (imp (graphAtom pathLookupPR [.var 1,shiftT2 j] (.var 0))
      (graphAtom pathLookupPR [shiftT2 x,shiftT2 j] (.var 0)))))

def tableAgreement (i lt : Nat) (R : Formula) (r k x : NTerm) : Formula :=
  .all (imp (.arith lt [.var 0,k.succ.rename Nat.succ] true)
    (tableValueAgreement i lt R (r.rename Nat.succ) (x.rename Nat.succ) (.var 0)))

def tableInvariant (i lt : Nat) (R : Formula) (r k x : NTerm) : Formula :=
  imp (graphAtom lengthPR [r] (.num 1))
      (.conj (graphAtom lengthPR [x] k.succ) (tableAgreement i lt R r k x))

theorem tableValueAgreeSubst (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (r x j : NTerm) (σ : Nat→NTerm) :
    (tableValueAgreement i lt R r x j).subst σ =
      tableValueAgreement i lt R (r.subst σ) (x.subst σ) (j.subst σ) := by
  simp only [tableValueAgreement,Formula.subst,imp,Formula.neg_subst,branchValueSubst _ _ _ hR,
    graphSubst,List.map_cons,List.map_nil,shiftT2Lift]
  rfl

theorem tableAgreementSubst (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (r k x : NTerm) (σ : Nat→NTerm) :
    (tableAgreement i lt R r k x).subst σ =
      tableAgreement i lt R (r.subst σ) (k.subst σ) (x.subst σ) := by
  simp only [tableAgreement,Formula.subst,imp,Formula.neg_subst,List.map_cons,List.map_nil,
    tableValueAgreeSubst _ _ _ hR,renameShiftSub]
  have h : k.succ.subst σ=(k.subst σ).succ := NTerm.subst_add _ _ _
  rw [h]; rfl

theorem tableInvariantSubst (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (r k x : NTerm) (σ : Nat→NTerm) :
    (tableInvariant i lt R r k x).subst σ =
      tableInvariant i lt R (r.subst σ) (k.subst σ) (x.subst σ) := by
  simp only [tableInvariant,Formula.subst,imp,Formula.neg_subst,graphSubst,List.map_cons,List.map_nil,
    tableAgreementSubst _ _ _ hR]
  rw [NTerm.succ,NTerm.subst_add]
  rfl

theorem tableInvariantRename (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (r k x : NTerm) (ρ : Nat→Nat) :
    (tableInvariant i lt R r k x).rename ρ =
      tableInvariant i lt R (r.rename ρ) (k.rename ρ) (x.rename ρ) := by
  rw [Formula.rename_as_subst,tableInvariantSubst _ _ _ hR]
  rfl

def tableInvFormula (i lt : Nat) (R : Formula) : Formula :=
  tableInvariant i lt R (.var 2) (.var 1) (.var 0)

theorem tableInvScope (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) :
    ∀ n∈(tableInvFormula i lt R).free,n<3 := by
  apply formulaBoundBySubst
  unfold tableInvFormula
  rw [tableInvariantSubst _ _ _ hR]
  rfl

theorem tableInvAt (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r k x : NTerm) :
    invAt (tableInvFormula i lt R) r k x=tableInvariant i lt R r k x := by
  unfold invAt tableInvFormula
  rw [tableInvariantSubst _ _ _ hR]; rfl

theorem tableAgreementAt (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r k x j : NTerm) :
    (imp (.arith lt [.var 0,k.succ.rename Nat.succ] true)
      (tableValueAgreement i lt R (r.rename Nat.succ) (x.rename Nat.succ) (.var 0))).at j =
      imp (.arith lt [j,k.succ] true) (tableValueAgreement i lt R r x j) := by
  simp only [Formula.at,Formula.subst,imp,Formula.neg_subst,List.map_cons,List.map_nil,tableValueAgreeSubst _ _ _ hR,shiftCancel]
  rfl

theorem tableValueAtY (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r x j y : NTerm) :
    (Formula.all (imp (branchValue i lt R (shiftT2 r) (shiftT2 j) (.var 1))
      (imp (graphAtom pathLookupPR [.var 1,shiftT2 j] (.var 0)) (graphAtom pathLookupPR [shiftT2 x,shiftT2 j] (.var 0))))).at y=
    .all (imp (branchValue i lt R (r.rename Nat.succ) (j.rename Nat.succ) (y.rename Nat.succ))
      (imp (graphAtom pathLookupPR [y.rename Nat.succ,j.rename Nat.succ] (.var 0))
        (graphAtom pathLookupPR [x.rename Nat.succ,j.rename Nat.succ] (.var 0)))) := by
  simp only [Formula.at,Formula.subst,imp,Formula.neg_subst,branchValueSubst _ _ _ hR,shiftT2,renameShiftSub,
    graphSubst,List.map_cons,List.map_nil,shiftCancel]
  rfl

theorem tableValueAtZ (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r x j y z : NTerm) :
    (imp (branchValue i lt R (r.rename Nat.succ) (j.rename Nat.succ) (y.rename Nat.succ))
      (imp (graphAtom pathLookupPR [y.rename Nat.succ,j.rename Nat.succ] (.var 0))
        (graphAtom pathLookupPR [x.rename Nat.succ,j.rename Nat.succ] (.var 0)))).at z=
    imp (branchValue i lt R r j y)
      (imp (graphAtom pathLookupPR [y,j] z) (graphAtom pathLookupPR [x,j] z)) := by
  simp only [Formula.at,Formula.subst,imp,Formula.neg_subst,branchValueSubst _ _ _ hR,
    graphSubst,List.map_cons,List.map_nil,shiftCancel]
  rfl

def tableAgreeElim (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r k x j y z : NTerm) (Γ : Sequent)
    (d : Derives B truth Γ (tableAgreement i lt R r k x))
    (hj : Derives B truth Γ (.arith lt [j,k.succ] true))
    (hy : Derives B truth Γ (branchValue i lt R r j y))
    (hz : Derives B truth Γ (graphAtom pathLookupPR [y,j] z)) :
    Derives B truth Γ (graphAtom pathLookupPR [x,j] z) := by
  have d₁:=allElim j d
  rw [tableAgreementAt _ _ _ hR] at d₁
  have d₂:=allElim y (impElim d₁ hj)
  rw [tableValueAtY _ _ _ hR] at d₂
  have d₃:=allElim z d₂
  rw [tableValueAtZ _ _ _ hR] at d₃
  exact impElim (impElim d₃ hy) hz

#print axioms tableInvScope
#print axioms tableAgreeElim
end ParameterFreeReaders.Buchholz.ID.ND
