import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyRelativeBranchStepR
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
open ReadyProof
variable {B:Bank}{history:PR 2}{op:PR 3}

def inductionTotalR (F:Formula)(t:NTerm)(base:ReadyProof.S B history op [F.at (.num 0)])
    (step:ReadyProof.S B history op [F.neg,F.shiftParams.at (.succ (.var 0))]):
    ReadyProof.S B history op [F.at t]:=
  wrapS (PRSource.inductionTotal F t base.val step.val) (PRAReady.inductionTotal F t base.val step.val base.property step.property)

def invTransportR (history:PR 2)(op:PR 3)(I:Formula)(hI:∀ n∈I.free,n<3)
    (hEq:∀ x y,runtimeTruth history op eqSymbol [x,y]=true↔x=y)(r k u v:NTerm):
    ReadyProof.S B history op [invAt I r k v,(invAt I r k u).neg,.arith eqSymbol [u,v] false]:=by
  let F:=invAt I (r.rename Nat.succ) (k.rename Nat.succ) (.var 0)
  have d:=wrapS (StandardProof.equalityTransport (B:=B) (truth:=runtimeTruth history op) eqSymbol hEq F u v)
    (PRAReady.equalityTransport hEq F u v)
  have e (x:NTerm):F.at x=invAt I r k x:=by
    unfold F Formula.at
    rw [invAtSubst _ hI,shiftCancel,shiftCancel];rfl
  rw [e,e] at d
  exact ReadyProof.weakenS (by simp [Sequent.Sub]) d

def branchInvZeroR (history:PR 2)(op:PR 3)(parity:PRSource.GraphParity (runtimeTruth history op)) (i : Nat) (R I : Formula)
    (hR : ∀ n∈R.free,n<2) (hI : ∀ n∈I.free,n<3)
    (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (initial : ∀ r : NTerm, ReadyProof.S B history op [invAt I r (.num 0) r]) (r : NTerm) :
    ReadyProof.S B history op [branchInv i ltSymbol R I r (.num 0)] := by
  change ReadyProof.D B history op [] (branchInv i ltSymbol R I r (.num 0))
  apply ReadyProof.impIntro
  apply ReadyProof.allIntro
  apply ReadyProof.impIntro
  let r' := r.rename Nat.succ
  let P := branchValue i ltSymbol R r' (.num 0) (.var 0)
  let Bad := Formula.row i r' false
  let Γ := [P,Bad]
  change ReadyProof.D B history op Γ (invAt I r' (.num 0) (.var 0))
  let E := Formula.arith eqSymbol [.var 0,r'] true
  have he : ReadyProof.D B history op Γ E := by
    apply ReadyProof.useSequent [P] (wrapS (relativeBranchRoot parity i ltSymbol eqSymbol R hR hEq r' (.var 0)) (relativeBranchRoot_ready history op parity i R hR hEq r' (.var 0)))
    intro z hz; have h:=List.mem_singleton.mp hz; subst z; exact ReadyProof.hyp List.mem_cons_self
  let E' := Formula.arith eqSymbol [r',.var 0] true
  have he' : ReadyProof.D B history op Γ E' := by
    apply ReadyProof.useSequent [E] (wrapS (eqSymClause eqSymbol hEq r' (.var 0)) (PRAReady.eqSymClause hEq r' (.var 0)))
    intro z hz; have h:=List.mem_singleton.mp hz; subst z; exact he
  let A := invAt I r' (.num 0) r'
  have hA : ReadyProof.D B history op Γ A := ReadyProof.theoremIn (initial r')
  apply ReadyProof.useSequent [A,E'] (invTransportR history op I hI hEq r' (.num 0) r' (.var 0))
  intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  by_cases h : z=A
  · subst z; exact hA
  · have he:=hz.resolve_left h; subst z; exact he'

def branchInvStepWithR (history:PR 2)(op:PR 3) (i : Nat) (R I : Formula)
    (hR : ∀ n∈R.free,n<2) (hI : ∀ n∈I.free,n<3)
    (total:∀ r k:NTerm, ReadyProof.D B history op [.row i r false] (branchTotal i ltSymbol R r k))
    (adjacent:∀ r j x y:NTerm, ReadyProof.D B history op [branchValue i ltSymbol R r j x,branchValue i ltSymbol R r j.succ y] (minRelBad i ltSymbol R y x))
    (step : ∀ r k x y, ReadyProof.D B history op [invAt I r k x,relAt R y x,branchValue i ltSymbol R r k x,branchValue i ltSymbol R r k.succ y] (invAt I r k.succ y))
    (r k : NTerm) :
    ReadyProof.D B history op [branchInv i ltSymbol R I r k] (branchInv i ltSymbol R I r k.succ) := by
  apply ReadyProof.impIntro
  apply ReadyProof.allIntro
  apply ReadyProof.impIntro
  simp only [List.map_cons,List.map_nil,Formula.rename,branchInvRename _ _ _ _ hR hI]
  let r₁:=r.rename Nat.succ
  let k₁:=k.rename Nat.succ
  let y₁ : NTerm := .var 0
  let P := branchValue i ltSymbol R r₁ k₁.succ y₁
  let Bad := Formula.row i r₁ false
  let H := branchInv i ltSymbol R I r₁ k₁
  let Γ := [P,Bad,H]
  have hs (t : NTerm) : t.succ.rename Nat.succ=(t.rename Nat.succ).succ := by cases t <;> rfl
  rw [hs]
  change ReadyProof.D B history op Γ (invAt I r₁ k₁.succ y₁)
  have hTotal : ReadyProof.D B history op Γ (branchTotal i ltSymbol R r₁ k₁) := by
    apply ReadyProof.useSequent [Bad] (total r₁ k₁)
    intro z hz; have h:=List.mem_singleton.mp hz; subst z; exact ReadyProof.hyp (by simp [Γ])
  apply ReadyProof.existsElim hTotal
  rw [invAtRename _ hI,hs]
  let r₂:=r₁.rename Nat.succ
  let k₂:=k₁.rename Nat.succ
  let y₂ : NTerm := .var 1
  let x₂ : NTerm := .var 0
  let V := branchValue i ltSymbol R r₂ k₂ x₂
  let Δ := V::Γ.map (Formula.rename Nat.succ)
  change ReadyProof.D B history op Δ (invAt I r₂ k₂.succ y₂)
  have hV : ReadyProof.D B history op Δ V := ReadyProof.hyp List.mem_cons_self
  have lifted (z : Formula) (hz : z∈Γ) : ReadyProof.D B history op Δ (z.rename Nat.succ) :=
    ReadyProof.hyp (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z,hz,rfl⟩))
  have hP := lifted P (by simp [Γ])
  have hBad := lifted Bad (by simp [Γ])
  have hH := lifted H (by simp [Γ])
  unfold P at hP
  rw [branchValueRename _ _ _ hR,hs] at hP
  unfold H at hH
  rw [branchInvRename _ _ _ _ hR hI] at hH
  have hA : ReadyProof.D B history op Δ (invAt I r₂ k₂ x₂) := branchInvElimR history op i R I hR hI r₂ k₂ x₂ Δ hH hBad hV
  let P' := branchValue i ltSymbol R r₂ k₂.succ y₂
  have hEdge : ReadyProof.D B history op Δ (minRelBad i ltSymbol R y₂ x₂) := by
    apply ReadyProof.useSequent [V,P'] (adjacent r₂ k₂ x₂ y₂)
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases h : z=V
    · subst z; exact hV
    · have e:=hz.resolve_left h; subst z; exact hP
  let Edge := relAt R y₂ x₂
  have hE : ReadyProof.D B history op Δ Edge := ReadyProof.andLeft (ReadyProof.andRight hEdge)
  apply ReadyProof.useSequent [invAt I r₂ k₂ x₂,Edge,V,P'] (step r₂ k₂ x₂ y₂)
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
def relativeBranchInvariantWithR (history:PR 2)(op:PR 3)(parity:PRSource.GraphParity (runtimeTruth history op)) (i : Nat) (R I : Formula)
    (hR : ∀ n∈R.free,n<2) (hI : ∀ n∈I.free,n<3)
    (total:∀ r k:NTerm, ReadyProof.D B history op [.row i r false] (branchTotal i ltSymbol R r k))
    (adjacent:∀ r j x y:NTerm, ReadyProof.D B history op [branchValue i ltSymbol R r j x,branchValue i ltSymbol R r j.succ y] (minRelBad i ltSymbol R y x))
    (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (initial : ∀ r : NTerm, ReadyProof.S B history op [invAt I r (.num 0) r])
    (step : ∀ r k x y, ReadyProof.D B history op [invAt I r k x,relAt R y x,branchValue i ltSymbol R r k x,branchValue i ltSymbol R r k.succ y] (invAt I r k.succ y))
    (r k : NTerm) : ReadyProof.S B history op [branchInv i ltSymbol R I r k] := by
  let F := branchInv i ltSymbol R I (r.rename Nat.succ) (.var 0)
  have he (x : NTerm) : F.at x=branchInv i ltSymbol R I r x := by
    unfold F Formula.at
    rw [branchInvSubst _ _ _ _ hR hI,shiftCancel]; rfl
  have hs : F.shiftParams.at (.var 0 : NTerm).succ=branchInv i ltSymbol R I (r.rename Nat.succ) (.var 0 : NTerm).succ := by
    unfold F Formula.shiftParams Formula.at
    rw [branchInvRename _ _ _ _ hR hI,branchInvSubst _ _ _ _ hR hI]
    cases r <;> rfl
  rw [←he]
  apply inductionTotalR F k
  · rw [he]; exact branchInvZeroR history op parity i R I hR hI hEq initial r
  · rw [hs]
    exact ReadyProof.weakenS (by simp [Sequent.Sub,F]) (branchInvStepWithR history op i R I hR hI total adjacent step (r.rename Nat.succ) (.var 0))


#print axioms relativeBranchInvariantWithR
end ParameterFreeReaders.Buchholz.ID.ND
