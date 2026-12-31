import ParameterFreeReadersCoding.RelativePathExistence
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open PRSource (graphAtom)
open Candidates.ND (Derives imp allElim impElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def pathAgreement (lt eq : Nat) (n m u v j : NTerm) : Formula :=
  .all (.all (imp (.arith lt [shiftT2 j,shiftT2 n] true)
    (imp (.arith lt [shiftT2 j,shiftT2 m] true)
      (imp (graphAtom pathLookupPR [shiftT2 u,shiftT2 j] (.var 1))
        (imp (graphAtom pathLookupPR [shiftT2 v,shiftT2 j] (.var 0))
          (.arith eq [.var 1,.var 0] true))))))

theorem pathAgreementSubst (lt eq : Nat) (n m u v j : NTerm) (σ : Nat→NTerm) :
    (pathAgreement lt eq n m u v j).subst σ=
      pathAgreement lt eq (n.subst σ) (m.subst σ) (u.subst σ) (v.subst σ) (j.subst σ) := by
  simp only [pathAgreement,imp,Formula.subst,Formula.neg_subst,List.map_cons,List.map_nil,shiftT2Lift,graphSubst]
  rfl

theorem pathAgreementRename (lt eq : Nat) (n m u v j : NTerm) (r : Nat→Nat) :
    (pathAgreement lt eq n m u v j).rename r=
      pathAgreement lt eq (n.rename r) (m.rename r) (u.rename r) (v.rename r) (j.rename r) := by
  rw [Formula.rename_as_subst,pathAgreementSubst,←NTerm.rename_as_subst,←NTerm.rename_as_subst,←NTerm.rename_as_subst,
    ←NTerm.rename_as_subst,←NTerm.rename_as_subst]

theorem agreementAtX (lt eq : Nat) (n m u v j x : NTerm) :
    (Formula.all (imp (.arith lt [shiftT2 j,shiftT2 n] true)
    (imp (.arith lt [shiftT2 j,shiftT2 m] true)
      (imp (graphAtom pathLookupPR [shiftT2 u,shiftT2 j] (.var 1))
        (imp (graphAtom pathLookupPR [shiftT2 v,shiftT2 j] (.var 0))
          (.arith eq [.var 1,.var 0] true)))))).at x=
    .all (imp (.arith lt [j.rename Nat.succ,n.rename Nat.succ] true)
      (imp (.arith lt [j.rename Nat.succ,m.rename Nat.succ] true)
        (imp (graphAtom pathLookupPR [u.rename Nat.succ,j.rename Nat.succ] (x.rename Nat.succ))
          (imp (graphAtom pathLookupPR [v.rename Nat.succ,j.rename Nat.succ] (.var 0))
            (.arith eq [x.rename Nat.succ,.var 0] true))))) := by
  simp only [Formula.at,Formula.subst,imp,Formula.neg_subst,List.map_cons,List.map_nil,graphSubst,shiftT2,renameShiftSub,shiftCancel]
  rfl

theorem agreementAtY (lt eq : Nat) (n m u v j x y : NTerm) :
    (imp (.arith lt [j.rename Nat.succ,n.rename Nat.succ] true)
      (imp (.arith lt [j.rename Nat.succ,m.rename Nat.succ] true)
        (imp (graphAtom pathLookupPR [u.rename Nat.succ,j.rename Nat.succ] (x.rename Nat.succ))
          (imp (graphAtom pathLookupPR [v.rename Nat.succ,j.rename Nat.succ] (.var 0))
            (.arith eq [x.rename Nat.succ,.var 0] true))))).at y=
    imp (.arith lt [j,n] true) (imp (.arith lt [j,m] true)
      (imp (graphAtom pathLookupPR [u,j] x) (imp (graphAtom pathLookupPR [v,j] y) (.arith eq [x,y] true)))) := by
  simp only [Formula.at,Formula.subst,imp,Formula.neg_subst,List.map_cons,List.map_nil,graphSubst,shiftCancel]
  rfl

def agreementElim (lt eq : Nat) (n m u v j x y : NTerm) (Γ : Sequent)
    (d : Derives B truth Γ (pathAgreement lt eq n m u v j))
    (hn : Derives B truth Γ (.arith lt [j,n] true)) (hm : Derives B truth Γ (.arith lt [j,m] true))
    (hx : Derives B truth Γ (graphAtom pathLookupPR [u,j] x)) (hy : Derives B truth Γ (graphAtom pathLookupPR [v,j] y)) :
    Derives B truth Γ (.arith eq [x,y] true) := by
  have d₁:=allElim x d
  rw [agreementAtX] at d₁
  have d₂:=allElim y d₁
  rw [agreementAtY] at d₂
  exact impElim (impElim (impElim (impElim d₂ hn) hm) hx) hy

def pathsAgree (i lt eq : Nat) (R : Formula) (n m r u v j : NTerm) : Formula :=
  imp (pathRecord i lt R n r u) (imp (pathRecord i lt R m r v) (pathAgreement lt eq n m u v j))

theorem pathsAgreeSubst (i lt eq : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (n m r u v j : NTerm) (σ : Nat→NTerm) :
    (pathsAgree i lt eq R n m r u v j).subst σ=
      pathsAgree i lt eq R (n.subst σ) (m.subst σ) (r.subst σ) (u.subst σ) (v.subst σ) (j.subst σ) := by
  simp only [pathsAgree,imp,Formula.subst,Formula.neg_subst,pathRecordSubst _ _ _ hR,pathAgreementSubst]

theorem pathsAgreeRename (i lt eq : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (n m r u v j : NTerm) (ρ : Nat→Nat) :
    (pathsAgree i lt eq R n m r u v j).rename ρ=
      pathsAgree i lt eq R (n.rename ρ) (m.rename ρ) (r.rename ρ) (u.rename ρ) (v.rename ρ) (j.rename ρ) := by
  rw [Formula.rename_as_subst,pathsAgreeSubst _ _ _ _ hR]
  rfl

#print axioms agreementElim
#print axioms pathsAgreeRename
end ParameterFreeReaders.Buchholz.ID.ND
