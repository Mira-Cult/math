import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleCanonicalR
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RelativeTableBaseReady
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
open ReadyProof
variable {B:Bank}
def relativeBranchStepR (history:PR 2)(op:PR 3)(parity:PRSource.GraphParity (runtimeTruth history op)) (i : Nat)
    (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y)
    (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y) (unique:∀ r j x y:NTerm, ReadyProof.D B history op [branchValue i ltSymbol R r j x,branchValue i ltSymbol R r j y] (.arith eqSymbol [x,y] true)) (r j x y : NTerm) :
    ReadyProof.D B history op [branchValue i ltSymbol R r j x,branchValue i ltSymbol R r j.succ y]
      (minRelBad i ltSymbol R y x) := by
  let P := branchValue i ltSymbol R r j x
  let Q := branchValue i ltSymbol R r j.succ y
  let Γ := [P,Q]
  apply ReadyProof.existsElim (ReadyProof.hyp (by simp [Γ]) : ReadyProof.D B history op Γ Q)
  let r₁:=r.rename Nat.succ
  let j₁:=j.rename Nat.succ
  let y₁:=y.rename Nat.succ
  let F:=branchTail i ltSymbol R r₁ j₁.succ y₁ (.var 0)
  let Γ₁ := F::Γ.map (Formula.rename Nat.succ)
  have hs (x : NTerm) : x.succ.rename Nat.succ=(x.rename Nat.succ).succ := by cases x <;> rfl
  rw [minRelBadRename _ _ _ hR]
  change ReadyProof.D B history op
      (branchTail i ltSymbol R r₁ (j.succ.rename Nat.succ) y₁ (.var 0)::Γ.map (Formula.rename Nat.succ))
      (minRelBad i ltSymbol R y₁ (x.rename Nat.succ))
  rw [hs]
  change ReadyProof.D B history op Γ₁ (minRelBad i ltSymbol R y₁ (x.rename Nat.succ))
  apply ReadyProof.existsElim (ReadyProof.hyp List.mem_cons_self : ReadyProof.D B history op Γ₁ F)
  rw [minRelBadRename _ _ _ hR]
  let r₂:=r₁.rename Nat.succ
  let j₂:=j₁.rename Nat.succ
  let y₂:=y₁.rename Nat.succ
  let x₂:=(x.rename Nat.succ).rename Nat.succ
  let n : NTerm := .var 1
  let u : NTerm := .var 0
  let A := branchRecord i ltSymbol R r₂ j₂.succ y₂ n u
  change ReadyProof.D B history op (branchRecord i ltSymbol R r₂ (j₁.succ.rename Nat.succ) y₂ n u::Γ₁.map (Formula.rename Nat.succ))
    (minRelBad i ltSymbol R y₂ x₂)
  rw [hs]
  let Γ₂ := A::Γ₁.map (Formula.rename Nat.succ)
  change ReadyProof.D B history op Γ₂ (minRelBad i ltSymbol R y₂ x₂)
  apply ReadyProof.withGraph parity pathLookupPR [u,j₂] rfl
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
  let A' := branchRecord i ltSymbol R r₃ j₃.succ y₃ n' u'
  let L := graphAtom pathLookupPR [u',j₃] x'
  let Δ := L::A'::(Γ₁.map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)
  change ReadyProof.D B history op Δ (minRelBad i ltSymbol R y₃ x₃)
  have hA : ReadyProof.D B history op Δ A' := ReadyProof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  have hL : ReadyProof.D B history op Δ L := ReadyProof.hyp List.mem_cons_self
  have hP : ReadyProof.D B history op Δ (pathRecord i ltSymbol R n' r₃ u') := ReadyProof.andLeft hA
  have hJ : ReadyProof.D B history op Δ (.arith ltSymbol [j₃.succ,n'] true) := ReadyProof.andLeft (ReadyProof.andRight hA)
  have hY : ReadyProof.D B history op Δ (graphAtom pathLookupPR [u',j₃.succ] y₃) := ReadyProof.andRight (ReadyProof.andRight hA)
  have hJ' : ReadyProof.D B history op Δ (.arith ltSymbol [j₃,n'] true) := by
    apply ReadyProof.useSequent [.arith ltSymbol [j₃.succ,n'] true] (wrapS (ltSuccDrop ltSymbol hLt j₃ n') (PRAReady.ltSuccDrop hLt j₃ n'))
    intro z hz; have he:=List.mem_singleton.mp hz; subst z; exact hJ
  let B₁ := branchValue i ltSymbol R r₃ j₃ x'
  let B₂ := branchValue i ltSymbol R r₃ j₃ x₃
  have hb₁ : ReadyProof.D B history op Δ B₁ := wrap (branchValueIntro i ltSymbol R hR r₃ j₃ x' n' u' Δ hP.val hJ'.val hL.val)
    (branchValueIntro_ready history op i R hR r₃ j₃ x' n' u' Δ hP.val hJ'.val hL.val hP.property hJ'.property hL.property)
  have hb₂ : ReadyProof.D B history op Δ B₂ := by
    have h : ((P.rename Nat.succ).rename Nat.succ).rename Nat.succ=B₂ := by
      unfold P
      rw [branchValueRename _ _ _ hR,branchValueRename _ _ _ hR,branchValueRename _ _ _ hR]
    rw [←h]
    apply ReadyProof.hyp
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    refine ⟨(P.rename Nat.succ).rename Nat.succ,?_,rfl⟩
    apply List.mem_map.mpr
    refine ⟨P.rename Nat.succ,?_,rfl⟩
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨P,List.mem_cons_self,rfl⟩
  let E := Formula.arith eqSymbol [x',x₃] true
  have he : ReadyProof.D B history op Δ E := by
    apply ReadyProof.useSequent [B₁,B₂] (unique r₃ j₃ x' x₃)
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=B₁
    · subst z; exact hb₁
    · have h:=hz.resolve_left he; subst z; exact hb₂
  let D := minRelBad i ltSymbol R y₃ x'
  have hd : ReadyProof.D B history op Δ D :=
    by
    let d:=ReadyProof.andRight (ReadyProof.andRight (ReadyProof.andRight hP))
    exact wrap (edgeCheckElim i ltSymbol R hR n' u' j₃ x' y₃ Δ d.val hJ.val hL.val hY.val)
      (edgeCheckElim_ready history op i R hR n' u' j₃ x' y₃ Δ d.val hJ.val hL.val hY.val d.property hJ.property hL.property hY.property)
  apply ReadyProof.useSequent [D,E] (wrapS (minRelTransportX i ltSymbol eqSymbol R hR hEq y₃ x' x₃) (minRelTransportX_ready history op i R hR hEq y₃ x' x₃))
  intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  by_cases h : z=D
  · subst z; exact hd
  · have e:=hz.resolve_left h; subst z; exact he


#print axioms relativeBranchStepR
end ParameterFreeReaders.Buchholz.ID.ND
