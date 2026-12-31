import ParameterFreeReadersCoding.RelativeBranchInvariant
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open PRSource (inductionTotal)
open Candidates (useSequent)
open Candidates.ND (Derives hyp theoremIn allIntro allElim impIntro impElim existsElim andLeft andRight imp)
variable {B : Bank} {truth : Nat→List Nat→Bool}
def branchInvStepWith (parity : PRSource.GraphParity truth) (i j lt eq : Nat) (R I : Formula)
    (hR : ∀ n∈R.free,n<2) (hI : ∀ n∈I.free,n<3)
    (hB : B.operator i=relationOperator i R) (hi : i<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (step : ∀ r k x y, Derives B truth [invAt I r k x,relAt R y x,branchValue i lt R r k x,branchValue i lt R r k.succ y] (invAt I r k.succ y))
    (r k : NTerm) :
    Derives B truth [branchInv i lt R I r k] (branchInv i lt R I r k.succ) := by
  apply impIntro
  apply allIntro
  apply impIntro
  simp only [List.map_cons,List.map_nil,Formula.rename,branchInvRename _ _ _ _ hR hI]
  let r₁:=r.rename Nat.succ
  let k₁:=k.rename Nat.succ
  let y₁ : NTerm := .var 0
  let P := branchValue i lt R r₁ k₁.succ y₁
  let Bad := Formula.row i r₁ false
  let H := branchInv i lt R I r₁ k₁
  let Γ := [P,Bad,H]
  have hs (t : NTerm) : t.succ.rename Nat.succ=(t.rename Nat.succ).succ := by cases t <;> rfl
  rw [hs]
  change Derives B truth Γ (invAt I r₁ k₁.succ y₁)
  have hTotal : Derives B truth Γ (branchTotal i lt R r₁ k₁) := by
    apply useSequent [Bad] (relativeBranchTotal parity i j lt eq R hR hB hi hN hj hLt hEq r₁ k₁)
    intro z hz; have h:=List.mem_singleton.mp hz; subst z; exact hyp (by simp [Γ])
  apply existsElim hTotal
  rw [invAtRename _ hI,hs]
  let r₂:=r₁.rename Nat.succ
  let k₂:=k₁.rename Nat.succ
  let y₂ : NTerm := .var 1
  let x₂ : NTerm := .var 0
  let V := branchValue i lt R r₂ k₂ x₂
  let Δ := V::Γ.map (Formula.rename Nat.succ)
  change Derives B truth Δ (invAt I r₂ k₂.succ y₂)
  have hV : Derives B truth Δ V := hyp List.mem_cons_self
  have lifted (z : Formula) (hz : z∈Γ) : Derives B truth Δ (z.rename Nat.succ) :=
    hyp (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z,hz,rfl⟩))
  have hP := lifted P (by simp [Γ])
  have hBad := lifted Bad (by simp [Γ])
  have hH := lifted H (by simp [Γ])
  unfold P at hP
  rw [branchValueRename _ _ _ hR,hs] at hP
  unfold H at hH
  rw [branchInvRename _ _ _ _ hR hI] at hH
  have hA : Derives B truth Δ (invAt I r₂ k₂ x₂) := branchInvElim i lt R I hR hI r₂ k₂ x₂ Δ hH hBad hV
  let P' := branchValue i lt R r₂ k₂.succ y₂
  have hEdge : Derives B truth Δ (minRelBad i lt R y₂ x₂) := by
    apply useSequent [V,P'] (relativeBranchStep parity i lt eq R hR hLt hEq r₂ k₂ x₂ y₂)
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases h : z=V
    · subst z; exact hV
    · have e:=hz.resolve_left h; subst z; exact hP
  let Edge := relAt R y₂ x₂
  have hE : Derives B truth Δ Edge := andLeft (andRight hEdge)
  apply useSequent [invAt I r₂ k₂ x₂,Edge,V,P'] (step r₂ k₂ x₂ y₂)
  intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  by_cases h : z=invAt I r₂ k₂ x₂
  · subst z; exact hA
  · have he:=hz.resolve_left h
    by_cases h2 : z=Edge
    · subst z; exact hE
    · have he2:=he.resolve_left h2
      by_cases h3 : z=V
      · subst z; exact hV
      · have he3:=he2.resolve_left h3; subst z; exact hP

/-- The source-definable branch preserves every three-slot finite
formula invariant whose base and step have actual finite derivations.
This is ordinary induction inside the same finite ID bank. -/
def relativeBranchInvariantWith (parity : PRSource.GraphParity truth) (i j lt eq : Nat) (R I : Formula)
    (hR : ∀ n∈R.free,n<2) (hI : ∀ n∈I.free,n<3)
    (hB : B.operator i=relationOperator i R) (hi : i<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (initial : ∀ r : NTerm, StandardProof B truth [invAt I r (.num 0) r])
    (step : ∀ r k x y, Derives B truth [invAt I r k x,relAt R y x,branchValue i lt R r k x,branchValue i lt R r k.succ y] (invAt I r k.succ y))
    (r k : NTerm) : StandardProof B truth [branchInv i lt R I r k] := by
  let F := branchInv i lt R I (r.rename Nat.succ) (.var 0)
  have he (x : NTerm) : F.at x=branchInv i lt R I r x := by
    unfold F Formula.at
    rw [branchInvSubst _ _ _ _ hR hI,shiftCancel]; rfl
  have hs : F.shiftParams.at (.var 0 : NTerm).succ=branchInv i lt R I (r.rename Nat.succ) (.var 0 : NTerm).succ := by
    unfold F Formula.shiftParams Formula.at
    rw [branchInvRename _ _ _ _ hR hI,branchInvSubst _ _ _ _ hR hI]
    cases r <;> rfl
  rw [←he]
  apply inductionTotal F k
  · rw [he]; exact branchInvZero parity i lt eq R I hR hI hEq initial r
  · rw [hs]
    exact .weaken (by simp [Sequent.Sub,F]) (branchInvStepWith parity i j lt eq R I hR hI hB hi hN hj hLt hEq step (r.rename Nat.succ) (.var 0))

#print axioms relativeBranchInvariantWith
end ParameterFreeReaders.Buchholz.ID.ND
