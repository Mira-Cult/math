import ParameterFreeReadersCoding.RelativeBranchRoot
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open PRSource (inductionTotal)
open Candidates (useSequent)
open Candidates.ND (Derives hyp theoremIn allIntro allElim impIntro impElim existsElim andLeft andRight imp)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- An invariant in a fixed formula with three free slots: node,
depth, starting root. It may contain any source row predicates. -/
def invAt (I : Formula) (r k x : NTerm) : Formula :=
  I.subst (fun | 0=>x | 1=>k | 2=>r | n+3=>.var n)

theorem invAtSubst (I : Formula) (hI : ∀ n∈I.free,n<3) (r k x : NTerm) (σ : Nat→NTerm) :
    (invAt I r k x).subst σ=invAt I (r.subst σ) (k.subst σ) (x.subst σ) := by
  unfold invAt
  rw [Formula.subst_comp]
  apply Formula.subst_congr
  intro n hn
  have h:=hI n hn
  have hc : n=0 ∨ n=1 ∨ n=2 := by omega
  rcases hc with rfl|rfl|rfl <;> rfl

theorem invAtRename (I : Formula) (hI : ∀ n∈I.free,n<3) (r k x : NTerm) (ρ : Nat→Nat) :
    (invAt I r k x).rename ρ=invAt I (r.rename ρ) (k.rename ρ) (x.rename ρ) := by
  rw [Formula.rename_as_subst,invAtSubst _ hI]; rfl

def boundInv (i lt : Nat) (R I : Formula) (r k : NTerm) : Formula :=
  .all (imp (branchValue i lt R (r.rename Nat.succ) (k.rename Nat.succ) (.var 0))
    (invAt I (r.rename Nat.succ) (k.rename Nat.succ) (.var 0)))

def branchInv (i lt : Nat) (R I : Formula) (r k : NTerm) : Formula :=
  imp (.row i r false) (boundInv i lt R I r k)

theorem boundInvSubst (i lt : Nat) (R I : Formula) (hR : ∀ n∈R.free,n<2) (hI : ∀ n∈I.free,n<3)
    (r k : NTerm) (σ : Nat→NTerm) :
    (boundInv i lt R I r k).subst σ=boundInv i lt R I (r.subst σ) (k.subst σ) := by
  simp only [boundInv,imp,Formula.subst,Formula.neg_subst,branchValueSubst _ _ _ hR,invAtSubst _ hI,renameShiftSub]
  rfl

theorem branchInvSubst (i lt : Nat) (R I : Formula) (hR : ∀ n∈R.free,n<2) (hI : ∀ n∈I.free,n<3)
    (r k : NTerm) (σ : Nat→NTerm) :
    (branchInv i lt R I r k).subst σ=branchInv i lt R I (r.subst σ) (k.subst σ) := by
  simp only [branchInv,imp,Formula.subst,Formula.neg_subst,boundInvSubst _ _ _ _ hR hI]

theorem branchInvRename (i lt : Nat) (R I : Formula) (hR : ∀ n∈R.free,n<2) (hI : ∀ n∈I.free,n<3)
    (r k : NTerm) (ρ : Nat→Nat) :
    (branchInv i lt R I r k).rename ρ=branchInv i lt R I (r.rename ρ) (k.rename ρ) := by
  rw [Formula.rename_as_subst,branchInvSubst _ _ _ _ hR hI]; rfl

theorem boundInvAt (i lt : Nat) (R I : Formula) (hR : ∀ n∈R.free,n<2) (hI : ∀ n∈I.free,n<3)
    (r k x : NTerm) :
    (imp (branchValue i lt R (r.rename Nat.succ) (k.rename Nat.succ) (.var 0))
      (invAt I (r.rename Nat.succ) (k.rename Nat.succ) (.var 0))).at x=
      imp (branchValue i lt R r k x) (invAt I r k x) := by
  simp only [Formula.at,imp,Formula.subst,Formula.neg_subst,branchValueSubst _ _ _ hR,invAtSubst _ hI,shiftCancel]
  rfl

def branchInvElim (i lt : Nat) (R I : Formula) (hR : ∀ n∈R.free,n<2) (hI : ∀ n∈I.free,n<3)
    (r k x : NTerm) (Γ : Sequent)
    (d : Derives B truth Γ (branchInv i lt R I r k))
    (hBad : Derives B truth Γ (.row i r false))
    (hValue : Derives B truth Γ (branchValue i lt R r k x)) :
    Derives B truth Γ (invAt I r k x) := by
  have h := allElim x (impElim d hBad)
  rw [boundInvAt _ _ _ _ hR hI] at h
  exact impElim h hValue

def invTransport (eq : Nat) (I : Formula) (hI : ∀ n∈I.free,n<3)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (r k u v : NTerm) :
    StandardProof B truth [invAt I r k v,(invAt I r k u).neg,.arith eq [u,v] false] := by
  let F:=invAt I (r.rename Nat.succ) (k.rename Nat.succ) (.var 0)
  have d:=StandardProof.equalityTransport (B:=B) (truth:=truth) eq hEq F u v
  have e (x : NTerm) : F.at x=invAt I r k x := by
    unfold F Formula.at
    rw [invAtSubst _ hI,shiftCancel,shiftCancel]; rfl
  rw [e,e] at d
  exact .weaken (by simp [Sequent.Sub]) d

def branchInvZero (parity : PRSource.GraphParity truth) (i lt eq : Nat) (R I : Formula)
    (hR : ∀ n∈R.free,n<2) (hI : ∀ n∈I.free,n<3)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (initial : ∀ r : NTerm, StandardProof B truth [invAt I r (.num 0) r]) (r : NTerm) :
    StandardProof B truth [branchInv i lt R I r (.num 0)] := by
  change Derives B truth [] (branchInv i lt R I r (.num 0))
  apply impIntro
  apply allIntro
  apply impIntro
  let r' := r.rename Nat.succ
  let P := branchValue i lt R r' (.num 0) (.var 0)
  let Bad := Formula.row i r' false
  let Γ := [P,Bad]
  change Derives B truth Γ (invAt I r' (.num 0) (.var 0))
  let E := Formula.arith eq [.var 0,r'] true
  have he : Derives B truth Γ E := by
    apply useSequent [P] (relativeBranchRoot parity i lt eq R hR hEq r' (.var 0))
    intro z hz; have h:=List.mem_singleton.mp hz; subst z; exact hyp List.mem_cons_self
  let E' := Formula.arith eq [r',.var 0] true
  have he' : Derives B truth Γ E' := by
    apply useSequent [E] (eqSymClause eq hEq r' (.var 0))
    intro z hz; have h:=List.mem_singleton.mp hz; subst z; exact he
  let A := invAt I r' (.num 0) r'
  have hA : Derives B truth Γ A := theoremIn (initial r')
  apply useSequent [A,E'] (invTransport eq I hI hEq r' (.num 0) r' (.var 0))
  intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  by_cases h : z=A
  · subst z; exact hA
  · have he:=hz.resolve_left h; subst z; exact he'

def branchInvStep (parity : PRSource.GraphParity truth) (i j lt eq : Nat) (R I : Formula)
    (hR : ∀ n∈R.free,n<2) (hI : ∀ n∈I.free,n<3)
    (hB : B.operator i=relationOperator i R) (hi : i<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (step : ∀ r k x y, Derives B truth [invAt I r k x,relAt R y x] (invAt I r k.succ y))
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
  apply useSequent [invAt I r₂ k₂ x₂,Edge] (step r₂ k₂ x₂ y₂)
  intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  by_cases h : z=invAt I r₂ k₂ x₂
  · subst z; exact hA
  · have e:=hz.resolve_left h; subst z; exact hE

/-- The source-definable branch preserves every three-slot finite
formula invariant whose base and step have actual finite derivations.
This is ordinary induction inside the same finite ID bank. -/
def relativeBranchInvariant (parity : PRSource.GraphParity truth) (i j lt eq : Nat) (R I : Formula)
    (hR : ∀ n∈R.free,n<2) (hI : ∀ n∈I.free,n<3)
    (hB : B.operator i=relationOperator i R) (hi : i<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (initial : ∀ r : NTerm, StandardProof B truth [invAt I r (.num 0) r])
    (step : ∀ r k x y, Derives B truth [invAt I r k x,relAt R y x] (invAt I r k.succ y))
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
    exact .weaken (by simp [Sequent.Sub,F]) (branchInvStep parity i j lt eq R I hR hI hB hi hN hj hLt hEq step (r.rename Nat.succ) (.var 0))

#print axioms relativeBranchInvariant
end ParameterFreeReaders.Buchholz.ID.ND
