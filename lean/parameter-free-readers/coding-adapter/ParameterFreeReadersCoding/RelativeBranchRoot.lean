import ParameterFreeReadersCoding.RelativeBranchStep
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open PRSource (graphAtom graphFunctional)
open Candidates (useSequent)
open Candidates.ND (Derives hyp andLeft andRight existsElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def relativeBranchRoot (parity : PRSource.GraphParity truth) (i lt eq : Nat)
    (R : Formula) (_hR : ∀ n∈R.free,n<2)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (r x : NTerm) :
    Derives B truth [branchValue i lt R r (.num 0) x] (.arith eq [x,r] true) := by
  let P := branchValue i lt R r (.num 0) x
  let Γ := [P]
  apply existsElim (hyp List.mem_cons_self : Derives B truth Γ P)
  let r₁:=r.rename Nat.succ
  let x₁:=x.rename Nat.succ
  let F:=branchTail i lt R r₁ (.num 0) x₁ (.var 0)
  let Γ₁ := F::Γ.map (Formula.rename Nat.succ)
  change Derives B truth Γ₁ (.arith eq [x₁,r₁] true)
  apply existsElim (hyp List.mem_cons_self : Derives B truth Γ₁ F)
  let r₂:=r₁.rename Nat.succ
  let x₂:=x₁.rename Nat.succ
  let n : NTerm := .var 1
  let u : NTerm := .var 0
  let A := branchRecord i lt R r₂ (.num 0) x₂ n u
  let Δ := A::Γ₁.map (Formula.rename Nat.succ)
  change Derives B truth Δ (.arith eq [x₂,r₂] true)
  have hA : Derives B truth Δ A := hyp List.mem_cons_self
  let X := graphAtom pathLookupPR [u,.num 0] x₂
  let Y := graphAtom pathLookupPR [u,.num 0] r₂
  have hX : Derives B truth Δ X := andRight (andRight hA)
  have hY : Derives B truth Δ Y := andLeft (andRight (andLeft hA))
  apply useSequent [X,Y] (graphFunctional parity eq hEq pathLookupPR [u,.num 0] rfl x₂ r₂)
  intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  by_cases he : z=X
  · subst z; exact hX
  · have h:=hz.resolve_left he; subst z; exact hY

def relativeBranchBad (i lt : Nat) (R : Formula) (_hR : ∀ n∈R.free,n<2) (r j x : NTerm) :
    Derives B truth [branchValue i lt R r j x] (.row i x false) := by
  let P := branchValue i lt R r j x
  let Γ := [P]
  apply existsElim (hyp List.mem_cons_self : Derives B truth Γ P)
  let r₁:=r.rename Nat.succ
  let j₁:=j.rename Nat.succ
  let x₁:=x.rename Nat.succ
  let F:=branchTail i lt R r₁ j₁ x₁ (.var 0)
  let Γ₁ := F::Γ.map (Formula.rename Nat.succ)
  change Derives B truth Γ₁ (.row i x₁ false)
  apply existsElim (hyp List.mem_cons_self : Derives B truth Γ₁ F)
  let r₂:=r₁.rename Nat.succ
  let j₂:=j₁.rename Nat.succ
  let x₂:=x₁.rename Nat.succ
  let n : NTerm := .var 1
  let u : NTerm := .var 0
  let A := branchRecord i lt R r₂ j₂ x₂ n u
  let Δ := A::Γ₁.map (Formula.rename Nat.succ)
  change Derives B truth Δ (.row i x₂ false)
  have hA : Derives B truth Δ A := hyp List.mem_cons_self
  exact nodeCheckElim i lt n u j₂ x₂ Δ (andLeft (andRight (andRight (andLeft hA))))
    (andLeft (andRight hA)) (andRight (andRight hA))

#print axioms relativeBranchRoot
#print axioms relativeBranchBad
end ParameterFreeReaders.Buchholz.ID.ND
