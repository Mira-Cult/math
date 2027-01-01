import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RelativeTableBaseReady
set_option maxRecDepth 4096
set_option maxHeartbeats 300000
namespace ParameterFreeReaders.Buchholz.ID

theorem branchRecordRename (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (r j x n u : NTerm) (ρ : Nat→Nat) :
    (ND.branchRecord i lt R r j x n u).rename ρ=
      ND.branchRecord i lt R (r.rename ρ) (j.rename ρ) (x.rename ρ) (n.rename ρ) (u.rename ρ) := by
  rw [Formula.rename_as_subst,ND.branchRecordSubst _ _ _ hR,←NTerm.rename_as_subst,←NTerm.rename_as_subst,←NTerm.rename_as_subst,←NTerm.rename_as_subst,←NTerm.rename_as_subst]

theorem invAtArg (I : Formula) (hI : ∀ n∈I.free,n<3) (r k x : NTerm) :
    (ND.invAt I (r.rename Nat.succ) (k.rename Nat.succ) (.var 0)).at x=ND.invAt I r k x := by
  unfold Formula.at
  rw [ND.invAtSubst _ hI,ND.shiftCancel,ND.shiftCancel]; rfl

theorem invAtArgNeg (I : Formula) (hI : ∀ n∈I.free,n<3) (r k x : NTerm) :
    (ND.invAt I (r.rename Nat.succ) (k.rename Nat.succ) (.var 0)).neg.at x=(ND.invAt I r k x).neg := by
  unfold Formula.at
  rw [Formula.neg_subst]
  exact congrArg Formula.neg (invAtArg I hI r k x)

theorem branchIndexAt (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r x j : NTerm) :
    (ND.branchValue i lt R (r.rename Nat.succ) (.var 0) (x.rename Nat.succ)).at j=ND.branchValue i lt R r j x := by
  unfold Formula.at
  rw [ND.branchValueSubst _ _ _ hR,ND.shiftCancel,ND.shiftCancel]; rfl

theorem branchIndexNegAt (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r x j : NTerm) :
    (ND.branchValue i lt R (r.rename Nat.succ) (.var 0) (x.rename Nat.succ)).neg.at j=(ND.branchValue i lt R r j x).neg := by
  unfold Formula.at
  rw [Formula.neg_subst]
  exact congrArg Formula.neg (branchIndexAt i lt R hR r x j)

theorem tableAgreementRename (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (r k x : NTerm) (ρ : Nat→Nat) :
    (ND.tableAgreement i lt R r k x).rename ρ=ND.tableAgreement i lt R (r.rename ρ) (k.rename ρ) (x.rename ρ) := by
  rw [Formula.rename_as_subst,ND.tableAgreementSubst _ _ _ hR,←NTerm.rename_as_subst,←NTerm.rename_as_subst,←NTerm.rename_as_subst]

theorem tableAgreementAtNorm (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r k x j : NTerm) :
    (Candidates.ND.imp (.arith lt [.var 0,(k.rename Nat.succ).succ] true)
      (ND.tableValueAgreement i lt R (r.rename Nat.succ) (x.rename Nat.succ) (.var 0))).at j=
      Candidates.ND.imp (.arith lt [j,k.succ] true) (ND.tableValueAgreement i lt R r x j) := by
  rw [←relativeRenameSucc]
  exact ND.tableAgreementAt i lt R hR r k x j

theorem relativeArithRename (s : Nat) (x y : NTerm) (b : Bool) (ρ : Nat→Nat) :
    (Formula.arith s [x,y] b).rename ρ=.arith s [x.rename ρ,y.rename ρ] b := rfl

attribute [local simp] branchRecordRename invAtArg invAtArgNeg branchIndexAt branchIndexNegAt tableAgreementRename tableAgreementAtNorm relativeArithRename
attribute [local simp] ND.branchValueSubst ND.branchValueRename ND.branchTailAt ND.branchValueAt ND.branchRecordAt
attribute [local simp] ND.tableCellSubst ND.tableCellRename ND.tableCellAt ND.tableAgreementAt ND.tableValueAtY ND.tableValueAtZ ND.tableValueAgreeSubst ND.tableAgreementSubst relativeRenameSucc
derive_ready_relative ND.relativeBranchUnique
derive_ready_relative ND.invTransport
derive_ready_relative ND.branchIndexTransport
end ParameterFreeReaders.Buchholz.ID
