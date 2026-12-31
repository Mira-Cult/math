import ParameterFreeReadersCoding.RelativeBranch
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom)
open Candidates (useSequent withGraph)
open Candidates.ND (Derives hyp theoremIn andIntro andLeft andRight existsElim impElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def branchRecordsAgree (parity : PRSource.GraphParity truth) (i lt eq : Nat)
    (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (r j x y n m u v : NTerm) :
    Derives B truth [branchRecord i lt R r j x n u,branchRecord i lt R r j y m v]
      (.arith eq [x,y] true) := by
  let P := branchRecord i lt R r j x n u
  let Q := branchRecord i lt R r j y m v
  let Γ := [P,Q]
  have hp : Derives B truth Γ P := hyp List.mem_cons_self
  have hq : Derives B truth Γ Q := hyp (by simp [Γ])
  have hP : Derives B truth Γ (pathRecord i lt R n r u) := andLeft hp
  have hQ : Derives B truth Γ (pathRecord i lt R m r v) := andLeft hq
  have hA : Derives B truth Γ (pathAgreement lt eq n m u v j) :=
    impElim (impElim (theoremIn (relativePathsAgree parity i lt eq R hR hLt hEq n m r u v j)) hP) hQ
  exact agreementElim lt eq n m u v j x y Γ hA (andLeft (andRight hp)) (andLeft (andRight hq))
    (andRight (andRight hp)) (andRight (andRight hq))

theorem branchRecordRename (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (r j x n u : NTerm) (ρ : Nat→Nat) :
    (branchRecord i lt R r j x n u).rename ρ=branchRecord i lt R (r.rename ρ) (j.rename ρ) (x.rename ρ) (n.rename ρ) (u.rename ρ) := by
  rw [Formula.rename_as_subst,branchRecordSubst _ _ _ hR]; rfl

def relativeBranchUnique (parity : PRSource.GraphParity truth) (i lt eq : Nat)
    (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (r j x y : NTerm) :
    Derives B truth [branchValue i lt R r j x,branchValue i lt R r j y] (.arith eq [x,y] true) := by
  let P := branchValue i lt R r j x
  let Q := branchValue i lt R r j y
  let Γ := [P,Q]
  apply existsElim (hyp List.mem_cons_self : Derives B truth Γ P)
  let r₁:=r.rename Nat.succ
  let j₁:=j.rename Nat.succ
  let x₁:=x.rename Nat.succ
  let F:=branchTail i lt R r₁ j₁ x₁ (.var 0)
  let Γ₁ := F::Γ.map (Formula.rename Nat.succ)
  change Derives B truth Γ₁ (.arith eq [x.rename Nat.succ,y.rename Nat.succ] true)
  apply existsElim (hyp List.mem_cons_self : Derives B truth Γ₁ F)
  let r₂:=r₁.rename Nat.succ
  let j₂:=j₁.rename Nat.succ
  let x₂:=x₁.rename Nat.succ
  let y₂:=(y.rename Nat.succ).rename Nat.succ
  let A := branchRecord i lt R r₂ j₂ x₂ (.var 1) (.var 0)
  let Γ₂ := A::Γ₁.map (Formula.rename Nat.succ)
  change Derives B truth Γ₂ (.arith eq [x₂,y₂] true)
  have hQ : Derives B truth Γ₂ ((Q.rename Nat.succ).rename Nat.succ) := by
    apply hyp
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    refine ⟨Q.rename Nat.succ,?_,rfl⟩
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨Q,by simp [Γ],rfl⟩
  unfold Q at hQ
  rw [branchValueRename _ _ _ hR,branchValueRename _ _ _ hR] at hQ
  apply existsElim hQ
  let G:=branchTail i lt R (r₂.rename Nat.succ) (j₂.rename Nat.succ) (y₂.rename Nat.succ) (.var 0)
  let Γ₃ := G::Γ₂.map (Formula.rename Nat.succ)
  change Derives B truth Γ₃ (.arith eq [x₂.rename Nat.succ,y₂.rename Nat.succ] true)
  apply existsElim (hyp List.mem_cons_self : Derives B truth Γ₃ G)
  let r₄:=shiftT2 r₂
  let j₄:=shiftT2 j₂
  let x₄:=shiftT2 x₂
  let y₄:=shiftT2 y₂
  let B' := branchRecord i lt R r₄ j₄ y₄ (.var 1) (.var 0)
  let A' := branchRecord i lt R r₄ j₄ x₄ (.var 3) (.var 2)
  let Δ := B'::Γ₃.map (Formula.rename Nat.succ)
  change Derives B truth Δ (.arith eq [x₄,y₄] true)
  have hA : Derives B truth Δ A' := by
    have he : (A.rename Nat.succ).rename Nat.succ=A' := by
      unfold A; rw [branchRecordRename _ _ _ hR,branchRecordRename _ _ _ hR]; rfl
    rw [←he]
    apply hyp
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    refine ⟨A.rename Nat.succ,?_,rfl⟩
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨A,List.mem_cons_self,rfl⟩
  apply useSequent [A',B'] (branchRecordsAgree parity i lt eq R hR hLt hEq r₄ j₄ x₄ y₄ (.var 3) (.var 1) (.var 2) (.var 0))
  intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  by_cases he : z=A'
  · subst z; exact hA
  · have h:=hz.resolve_left he; subst z; exact hyp List.mem_cons_self

#print axioms branchRecordsAgree
#print axioms relativeBranchUnique
end ParameterFreeReaders.Buchholz.ID.ND
