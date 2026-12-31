import ParameterFreeReadersCoding.RelativePathCode
import ParameterFreeReadersCoding.CandidateRuleComposition
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.PackedWords
open PRSource (graphAtom graphRename)
open Candidates.ND (Derives imp hyp impIntro impElim allIntro allElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

theorem graphSubst {n : Nat} (p : PR n) (xs : List NTerm) (y : NTerm) (σ : Nat→NTerm) :
    (graphAtom p xs y).subst σ=graphAtom p (xs.map (NTerm.subst σ)) (y.subst σ) := rfl

def shiftT2 (x : NTerm) : NTerm := (x.rename Nat.succ).rename Nat.succ
def shiftT3 (x : NTerm) : NTerm := (shiftT2 x).rename Nat.succ

def nodeChecks (i lt : Nat) (n u : NTerm) : Formula :=
  .all (.all (imp (.arith lt [.var 1,shiftT2 n] true)
    (imp (graphAtom pathLookupPR [shiftT2 u,.var 1] (.var 0)) (.row i (.var 0) false))))

def edgeChecks (i lt : Nat) (R : Formula) (n u : NTerm) : Formula :=
  .all (.all (.all (imp (.arith lt [.shifted 2 0,shiftT3 n] true)
    (imp (graphAtom pathLookupPR [shiftT3 u,.var 2] (.var 1))
      (imp (graphAtom pathLookupPR [shiftT3 u,.shifted 2 0] (.var 0))
        (minRelBad i lt R (.var 0) (.var 1)))))))

def pathRecord (i lt : Nat) (R : Formula) (n root u : NTerm) : Formula :=
  .conj (graphAtom lengthPR [u] n)
    (.conj (graphAtom pathLookupPR [u,.num 0] root)
      (.conj (nodeChecks i lt n u) (edgeChecks i lt R n u)))

theorem shiftT2Lift (t : NTerm) (σ : Nat→NTerm) :
    (shiftT2 t).subst (subLift (subLift σ))=shiftT2 (t.subst σ) := by
  unfold shiftT2
  rw [renameShiftSub,renameShiftSub]

theorem shiftT3Lift (t : NTerm) (σ : Nat→NTerm) :
    (shiftT3 t).subst (subLift (subLift (subLift σ)))=shiftT3 (t.subst σ) := by
  unfold shiftT3
  rw [renameShiftSub,shiftT2Lift]

theorem nodeChecksSubst (i lt : Nat) (n u : NTerm) (σ : Nat→NTerm) :
    (nodeChecks i lt n u).subst σ=nodeChecks i lt (n.subst σ) (u.subst σ) := by
  simp only [nodeChecks,imp,Formula.subst,Formula.neg_subst,List.map_cons,List.map_nil,shiftT2Lift,graphSubst]
  rfl

theorem edgeChecksSubst (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (n u : NTerm) (σ : Nat→NTerm) :
    (edgeChecks i lt R n u).subst σ=edgeChecks i lt R (n.subst σ) (u.subst σ) := by
  simp only [edgeChecks,imp,Formula.subst,Formula.neg_subst,List.map_cons,List.map_nil,shiftT3Lift,graphSubst,minRelBadSubst _ _ _ hR]
  rfl

theorem pathRecordSubst (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (n root u : NTerm) (σ : Nat→NTerm) :
    (pathRecord i lt R n root u).subst σ=pathRecord i lt R (n.subst σ) (root.subst σ) (u.subst σ) := by
  simp only [pathRecord,Formula.subst,graphSubst,List.map_cons,List.map_nil,nodeChecksSubst,edgeChecksSubst _ _ _ hR]
  rfl

theorem pathRecordRename (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (n root u : NTerm) (r : Nat→Nat) :
    (pathRecord i lt R n root u).rename r=pathRecord i lt R (n.rename r) (root.rename r) (u.rename r) := by
  rw [Formula.rename_as_subst,pathRecordSubst _ _ _ hR,←NTerm.rename_as_subst,←NTerm.rename_as_subst,←NTerm.rename_as_subst]

theorem nodeChecksAt (i lt : Nat) (n u j : NTerm) :
    (Formula.all (imp (.arith lt [.var 1,shiftT2 n] true)
      (imp (graphAtom pathLookupPR [shiftT2 u,.var 1] (.var 0)) (.row i (.var 0) false)))).at j=
    .all (imp (.arith lt [j.rename Nat.succ,n.rename Nat.succ] true)
      (imp (graphAtom pathLookupPR [u.rename Nat.succ,j.rename Nat.succ] (.var 0)) (.row i (.var 0) false))) := by
  simp only [Formula.at,Formula.subst,imp,Formula.neg_subst,List.map_cons,List.map_nil,graphSubst,shiftT2,renameShiftSub]
  have h (x : NTerm) : (x.rename Nat.succ).subst (argSub j)=x := by rw [NTerm.rename_subst]; exact NTerm.subst_var x
  simp only [h]
  rfl

theorem nodeCheckBodyAt (i lt : Nat) (n u j x : NTerm) :
    (imp (.arith lt [j.rename Nat.succ,n.rename Nat.succ] true)
      (imp (graphAtom pathLookupPR [u.rename Nat.succ,j.rename Nat.succ] (.var 0)) (.row i (.var 0) false))).at x=
    imp (.arith lt [j,n] true) (imp (graphAtom pathLookupPR [u,j] x) (.row i x false)) := by
  simp only [Formula.at,Formula.subst,imp,Formula.neg_subst,List.map_cons,List.map_nil,graphSubst]
  have h (t : NTerm) : (t.rename Nat.succ).subst (argSub x)=t := by rw [NTerm.rename_subst]; exact NTerm.subst_var t
  simp only [h]
  rfl

def nodeCheckElim (i lt : Nat) (n u j x : NTerm) (Γ : Sequent)
    (d : Derives B truth Γ (nodeChecks i lt n u))
    (hj : Derives B truth Γ (.arith lt [j,n] true))
    (hx : Derives B truth Γ (graphAtom pathLookupPR [u,j] x)) :
    Derives B truth Γ (.row i x false) := by
  have h:=allElim j d
  rw [nodeChecksAt] at h
  have h':=allElim x h
  rw [nodeCheckBodyAt] at h'
  exact impElim (impElim h' hj) hx

#print axioms pathRecordRename
#print axioms nodeCheckElim
end ParameterFreeReaders.Buchholz.ID.ND

namespace ParameterFreeReaders.Buchholz.ID.ND
open PRSource (graphAtom)
open Candidates.ND (Derives imp allElim impElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

theorem shiftCancel (x t : NTerm) : (t.rename Nat.succ).subst (argSub x)=t := by rw [NTerm.rename_subst]; exact NTerm.subst_var t

theorem edgeChecksAtJ (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (n u j : NTerm) :
    (Formula.all (.all (imp (.arith lt [.shifted 2 0,shiftT3 n] true)
      (imp (graphAtom pathLookupPR [shiftT3 u,.var 2] (.var 1))
        (imp (graphAtom pathLookupPR [shiftT3 u,.shifted 2 0] (.var 0)) (minRelBad i lt R (.var 0) (.var 1))))))).at j =
    .all (.all (imp (.arith lt [shiftT2 j.succ,shiftT2 n] true)
      (imp (graphAtom pathLookupPR [shiftT2 u,shiftT2 j] (.var 1))
        (imp (graphAtom pathLookupPR [shiftT2 u,shiftT2 j.succ] (.var 0)) (minRelBad i lt R (.var 0) (.var 1)))))) := by
  simp only [Formula.at,Formula.subst,imp,Formula.neg_subst,List.map_cons,List.map_nil,graphSubst,shiftT3,shiftT2,
    renameShiftSub,minRelBadSubst _ _ _ hR,shiftCancel]
  cases j <;> rfl

theorem edgeChecksAtX (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (n u j x : NTerm) :
    (Formula.all (imp (.arith lt [shiftT2 j.succ,shiftT2 n] true)
      (imp (graphAtom pathLookupPR [shiftT2 u,shiftT2 j] (.var 1))
        (imp (graphAtom pathLookupPR [shiftT2 u,shiftT2 j.succ] (.var 0)) (minRelBad i lt R (.var 0) (.var 1)))))).at x =
    .all (imp (.arith lt [j.succ.rename Nat.succ,n.rename Nat.succ] true)
      (imp (graphAtom pathLookupPR [u.rename Nat.succ,j.rename Nat.succ] (x.rename Nat.succ))
        (imp (graphAtom pathLookupPR [u.rename Nat.succ,j.succ.rename Nat.succ] (.var 0)) (minRelBad i lt R (.var 0) (x.rename Nat.succ))))) := by
  simp only [Formula.at,Formula.subst,imp,Formula.neg_subst,List.map_cons,List.map_nil,graphSubst,shiftT2,
    renameShiftSub,minRelBadSubst _ _ _ hR,shiftCancel]
  rfl

theorem edgeChecksAtY (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (n u j x y : NTerm) :
    (imp (.arith lt [j.succ.rename Nat.succ,n.rename Nat.succ] true)
      (imp (graphAtom pathLookupPR [u.rename Nat.succ,j.rename Nat.succ] (x.rename Nat.succ))
        (imp (graphAtom pathLookupPR [u.rename Nat.succ,j.succ.rename Nat.succ] (.var 0)) (minRelBad i lt R (.var 0) (x.rename Nat.succ))))).at y =
    imp (.arith lt [j.succ,n] true)
      (imp (graphAtom pathLookupPR [u,j] x)
        (imp (graphAtom pathLookupPR [u,j.succ] y) (minRelBad i lt R y x))) := by
  simp only [Formula.at,Formula.subst,imp,Formula.neg_subst,List.map_cons,List.map_nil,graphSubst,
    minRelBadSubst _ _ _ hR,shiftCancel]
  rfl

def edgeCheckElim (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (n u j x y : NTerm) (Γ : Sequent)
    (d : Derives B truth Γ (edgeChecks i lt R n u))
    (hj : Derives B truth Γ (.arith lt [j.succ,n] true))
    (hx : Derives B truth Γ (graphAtom pathLookupPR [u,j] x))
    (hy : Derives B truth Γ (graphAtom pathLookupPR [u,j.succ] y)) :
    Derives B truth Γ (minRelBad i lt R y x) := by
  have d₁:=allElim j d
  rw [edgeChecksAtJ _ _ _ hR] at d₁
  have d₂:=allElim x d₁
  rw [edgeChecksAtX _ _ _ hR] at d₂
  have d₃:=allElim y d₂
  rw [edgeChecksAtY _ _ _ hR] at d₃
  exact impElim (impElim (impElim d₃ hj) hx) hy

#print axioms edgeCheckElim
end ParameterFreeReaders.Buchholz.ID.ND
