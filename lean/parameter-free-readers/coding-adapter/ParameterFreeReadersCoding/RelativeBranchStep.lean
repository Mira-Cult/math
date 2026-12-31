import ParameterFreeReadersCoding.RelativeBranchAgreement
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open PRSource (graphAtom graphRename graphBody)
open Candidates (useSequent withGraph)
open Candidates.ND (Derives hyp andLeft andRight existsElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- Adjacent values of the source-definable branch satisfy the actual
least missing relative edge condition. This does not introduce a new
second-order path axiom or depend on an external branch. -/
def relativeBranchStep (parity : PRSource.GraphParity truth) (i lt eq : Nat)
    (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (r j x y : NTerm) :
    Derives B truth [branchValue i lt R r j x,branchValue i lt R r j.succ y]
      (minRelBad i lt R y x) := by
  let P := branchValue i lt R r j x
  let Q := branchValue i lt R r j.succ y
  let Γ := [P,Q]
  apply existsElim (hyp (by simp [Γ]) : Derives B truth Γ Q)
  let r₁:=r.rename Nat.succ
  let j₁:=j.rename Nat.succ
  let y₁:=y.rename Nat.succ
  let F:=branchTail i lt R r₁ j₁.succ y₁ (.var 0)
  let Γ₁ := F::Γ.map (Formula.rename Nat.succ)
  have hs (x : NTerm) : x.succ.rename Nat.succ=(x.rename Nat.succ).succ := by cases x <;> rfl
  rw [minRelBadRename _ _ _ hR]
  change Derives B truth
      (branchTail i lt R r₁ (j.succ.rename Nat.succ) y₁ (.var 0)::Γ.map (Formula.rename Nat.succ))
      (minRelBad i lt R y₁ (x.rename Nat.succ))
  rw [hs]
  change Derives B truth Γ₁ (minRelBad i lt R y₁ (x.rename Nat.succ))
  apply existsElim (hyp List.mem_cons_self : Derives B truth Γ₁ F)
  rw [minRelBadRename _ _ _ hR]
  let r₂:=r₁.rename Nat.succ
  let j₂:=j₁.rename Nat.succ
  let y₂:=y₁.rename Nat.succ
  let x₂:=(x.rename Nat.succ).rename Nat.succ
  let n : NTerm := .var 1
  let u : NTerm := .var 0
  let A := branchRecord i lt R r₂ j₂.succ y₂ n u
  change Derives B truth (branchRecord i lt R r₂ (j₁.succ.rename Nat.succ) y₂ n u::Γ₁.map (Formula.rename Nat.succ))
    (minRelBad i lt R y₂ x₂)
  rw [hs]
  let Γ₂ := A::Γ₁.map (Formula.rename Nat.succ)
  change Derives B truth Γ₂ (minRelBad i lt R y₂ x₂)
  apply withGraph parity pathLookupPR [u,j₂] rfl
  simp only [Γ₂,List.map_cons,graphBody,minRelBadRename _ _ _ hR]
  unfold A
  rw [branchRecordRename _ _ _ hR,hs]
  let r₃:=r₂.rename Nat.succ
  let j₃:=j₂.rename Nat.succ
  let y₃:=y₂.rename Nat.succ
  let x₃:=x₂.rename Nat.succ
  let n' : NTerm := .var 2
  let u' : NTerm := .var 1
  let x' : NTerm := .var 0
  let A' := branchRecord i lt R r₃ j₃.succ y₃ n' u'
  let L := graphAtom pathLookupPR [u',j₃] x'
  let Δ := L::A'::(Γ₁.map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)
  change Derives B truth Δ (minRelBad i lt R y₃ x₃)
  have hA : Derives B truth Δ A' := hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  have hL : Derives B truth Δ L := hyp List.mem_cons_self
  have hP : Derives B truth Δ (pathRecord i lt R n' r₃ u') := andLeft hA
  have hJ : Derives B truth Δ (.arith lt [j₃.succ,n'] true) := andLeft (andRight hA)
  have hY : Derives B truth Δ (graphAtom pathLookupPR [u',j₃.succ] y₃) := andRight (andRight hA)
  have hJ' : Derives B truth Δ (.arith lt [j₃,n'] true) := by
    apply useSequent [.arith lt [j₃.succ,n'] true] (ltSuccDrop lt hLt j₃ n')
    intro z hz; have he:=List.mem_singleton.mp hz; subst z; exact hJ
  let B₁ := branchValue i lt R r₃ j₃ x'
  let B₂ := branchValue i lt R r₃ j₃ x₃
  have hb₁ : Derives B truth Δ B₁ := branchValueIntro i lt R hR r₃ j₃ x' n' u' Δ hP hJ' hL
  have hb₂ : Derives B truth Δ B₂ := by
    have h : ((P.rename Nat.succ).rename Nat.succ).rename Nat.succ=B₂ := by
      unfold P
      rw [branchValueRename _ _ _ hR,branchValueRename _ _ _ hR,branchValueRename _ _ _ hR]
    rw [←h]
    apply hyp
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    refine ⟨(P.rename Nat.succ).rename Nat.succ,?_,rfl⟩
    apply List.mem_map.mpr
    refine ⟨P.rename Nat.succ,?_,rfl⟩
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨P,List.mem_cons_self,rfl⟩
  let E := Formula.arith eq [x',x₃] true
  have he : Derives B truth Δ E := by
    apply useSequent [B₁,B₂] (relativeBranchUnique parity i lt eq R hR hLt hEq r₃ j₃ x' x₃)
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=B₁
    · subst z; exact hb₁
    · have h:=hz.resolve_left he; subst z; exact hb₂
  let D := minRelBad i lt R y₃ x'
  have hd : Derives B truth Δ D :=
    edgeCheckElim i lt R hR n' u' j₃ x' y₃ Δ (andRight (andRight (andRight hP))) hJ hL hY
  apply useSequent [D,E] (minRelTransportX i lt eq R hR hEq y₃ x' x₃)
  intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  by_cases h : z=D
  · subst z; exact hd
  · have e:=hz.resolve_left h; subst z; exact he

#print axioms relativeBranchStep
end ParameterFreeReaders.Buchholz.ID.ND
