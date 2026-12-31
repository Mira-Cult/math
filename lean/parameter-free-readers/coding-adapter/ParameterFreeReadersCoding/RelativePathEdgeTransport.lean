import ParameterFreeReadersCoding.RelativePathNodes
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates (Guard)
variable {B : Bank} {truth : Nat→List Nat→Bool}

theorem minRelBadRename (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (x y : NTerm) (r : Nat→Nat) :
    (minRelBad i lt R y x).rename r=minRelBad i lt R (y.rename r) (x.rename r) := by
  rw [Formula.rename_as_subst,minRelBadSubst _ _ _ hR,←NTerm.rename_as_subst,←NTerm.rename_as_subst]

def minRelTransportY (i lt eq : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (x u v : NTerm) :
    StandardProof B truth [minRelBad i lt R v x,(minRelBad i lt R u x).neg,.arith eq [u,v] false] := by
  let F := minRelBad i lt R (.var 0) (x.rename Nat.succ)
  have d:=StandardProof.equalityTransport (B:=B) (truth:=truth) eq hEq F u v
  have e (w : NTerm) : F.at w=minRelBad i lt R w x := by
    unfold F Formula.at
    rw [minRelBadSubst _ _ _ hR,shiftCancel]
    rfl
  rw [e,e] at d
  exact .weaken (by simp [Sequent.Sub]) d

def minRelTransportX (i lt eq : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (y u v : NTerm) :
    StandardProof B truth [minRelBad i lt R y v,(minRelBad i lt R y u).neg,.arith eq [u,v] false] := by
  let F := minRelBad i lt R (y.rename Nat.succ) (.var 0)
  have d:=StandardProof.equalityTransport (B:=B) (truth:=truth) eq hEq F u v
  have e (w : NTerm) : F.at w=minRelBad i lt R y w := by
    unfold F Formula.at
    rw [minRelBadSubst _ _ _ hR,shiftCancel]
    rfl
  rw [e,e] at d
  exact .weaken (by simp [Sequent.Sub]) d

def eqSymClause (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (u v : NTerm) :
    StandardProof B truth [.arith eq [u,v] true,.arith eq [v,u] false] := by
  apply guardedArithmetic [⟨eq,[v,u],true⟩] ⟨eq,[u,v],true⟩
  intro env h
  exact (hEq _ _).mpr ((hEq _ _).mp (h _ List.mem_cons_self)).symm

def eqSuccReflect (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (u v : NTerm) :
    StandardProof B truth [.arith eq [u,v] true,.arith eq [u.succ,v.succ] false] := by
  apply guardedArithmetic [⟨eq,[u.succ,v.succ],true⟩] ⟨eq,[u,v],true⟩
  intro env h
  have he: u.succ.eval env=v.succ.eval env := (hEq _ _).mp (h _ List.mem_cons_self)
  rw [NTerm.succ,NTerm.eval_add,NTerm.succ,NTerm.eval_add] at he
  exact (hEq _ _).mpr (by omega)

#print axioms minRelTransportY
#print axioms minRelTransportX
#print axioms eqSuccReflect
end ParameterFreeReaders.Buchholz.ID.ND
