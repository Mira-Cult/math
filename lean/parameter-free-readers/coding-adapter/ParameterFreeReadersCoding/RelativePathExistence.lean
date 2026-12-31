import ParameterFreeReadersCoding.RelativePathRecordRules
import ParameterFreeReadersCoding.PRGraphRecursion
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open ParameterFreeReaders.PackedWords (lengthPR)
open PRSource (graphAtom graphRename graphBody inductionTotal)
open Candidates (useSequent withGraph)
open Candidates.ND (Derives hyp theoremIn andLeft andRight orElim existsElim existsIntro imp impIntro impElim contradiction)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def pathExists (i lt : Nat) (R : Formula) (k r : NTerm) : Formula :=
  .ex (pathRecord i lt R (k.succ.rename Nat.succ) (r.rename Nat.succ) (.var 0))

theorem succSubst (t : NTerm) (σ : Nat→NTerm) : t.succ.subst σ=(t.subst σ).succ := by
  cases t with
  | var n=>rfl
  | num n=>rfl
  | shifted n k=>cases he : σ n <;> simp [he,NTerm.succ,NTerm.add,NTerm.subst,Nat.add_assoc]

theorem pathExistsSubst (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (k r : NTerm) (σ : Nat→NTerm) :
    (pathExists i lt R k r).subst σ=pathExists i lt R (k.subst σ) (r.subst σ) := by
  simp only [pathExists,Formula.subst,pathRecordSubst _ _ _ hR,renameShiftSub,succSubst]
  rfl

theorem pathExistsRename (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (k r : NTerm) (s : Nat→Nat) :
    (pathExists i lt R k r).rename s=pathExists i lt R (k.rename s) (r.rename s) := by
  rw [Formula.rename_as_subst,pathExistsSubst _ _ _ hR,←NTerm.rename_as_subst,←NTerm.rename_as_subst]

theorem pathExistsAt (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (k r u : NTerm) :
    (pathRecord i lt R (k.succ.rename Nat.succ) (r.rename Nat.succ) (.var 0)).at u=
      pathRecord i lt R k.succ r u := by
  rw [Formula.at,pathRecordSubst _ _ _ hR,shiftCancel,shiftCancel]
  rfl

def pathTotal (i lt : Nat) (R : Formula) (k r : NTerm) : Formula :=
  imp (.row i r false) (pathExists i lt R k r)

theorem pathTotalSubst (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (k r : NTerm) (σ : Nat→NTerm) :
    (pathTotal i lt R k r).subst σ=pathTotal i lt R (k.subst σ) (r.subst σ) := by
  simp only [pathTotal,imp,Formula.subst,Formula.neg_subst,pathExistsSubst _ _ _ hR]

theorem pathTotalRename (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (k r : NTerm) (s : Nat→Nat) :
    (pathTotal i lt R k r).rename s=pathTotal i lt R (k.rename s) (r.rename s) := by
  rw [Formula.rename_as_subst,pathTotalSubst _ _ _ hR,←NTerm.rename_as_subst,←NTerm.rename_as_subst]

def pathTotalZero (parity : PRSource.GraphParity truth) (i lt eq : Nat)
    (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (r : NTerm) :
    StandardProof B truth [pathTotal i lt R (.num 0) r] := by
  change Derives B truth [] (imp (.row i r false) (pathExists i lt R (.num 0) r))
  apply impIntro
  apply withGraph parity pathSingletonPR [r] rfl
  simp only [List.map_cons,List.map_nil,Formula.rename,graphBody,pathExistsRename _ _ _ hR]
  let r' := r.rename Nat.succ
  let G := graphAtom pathSingletonPR [r'] (.var 0)
  let Bad := Formula.row i r' false
  let Γ := [G,Bad]
  change Derives B truth Γ (pathExists i lt R (.num 0) r')
  apply existsIntro (.var 0)
  rw [pathExistsAt _ _ _ hR]
  apply useSequent [Bad,G] (pathSingletonRecord parity i lt eq R hR hLt hEq r' (.var 0))
  intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  exact hyp (by simp only [Γ,List.mem_cons]; grind)

/-- Actual proof of a full canonical path extension, using a least
missing child of the current last node and literal PR path append. -/
def pathTotalStep (parity : PRSource.GraphParity truth) (i j lt eq : Nat)
    (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hB : B.operator i=relationOperator i R) (hi : i<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (k r : NTerm) :
    Derives B truth [pathTotal i lt R k r] (pathTotal i lt R k.succ r) := by
  apply impIntro
  let Bad := Formula.row i r false
  let Old := pathTotal i lt R k r
  let Γ := [Bad,Old]
  change Derives B truth Γ (pathExists i lt R k.succ r)
  have d : Derives B truth Γ (pathExists i lt R k r) := impElim (hyp (List.mem_cons_of_mem _ List.mem_cons_self) : Derives B truth Γ Old) (hyp List.mem_cons_self)
  apply existsElim d
  simp only [Γ,List.map_cons,List.map_nil,pathExistsRename _ _ _ hR]
  let k₁:=k.rename Nat.succ
  let r₁:=r.rename Nat.succ
  let u₁ : NTerm := .var 0
  let P₁ := pathRecord i lt R k₁.succ r₁ u₁
  let Γ₁ := P₁::Γ.map (Formula.rename Nat.succ)
  have hs (x : NTerm) : x.succ.rename Nat.succ=(x.rename Nat.succ).succ := by cases x <;> rfl
  rw [hs]
  change Derives B truth Γ₁ (pathExists i lt R k₁.succ r₁)
  apply withGraph parity pathLookupPR [u₁,k₁] rfl
  simp only [Γ₁,List.map_cons,graphBody,pathExistsRename _ _ _ hR,hs]
  unfold P₁
  rw [pathRecordRename _ _ _ hR,hs]
  let k₂:=k₁.rename Nat.succ
  let r₂:=r₁.rename Nat.succ
  let u₂ : NTerm := .var 1
  let b₂ : NTerm := .var 0
  let P₂ := pathRecord i lt R k₂.succ r₂ u₂
  let L₂ := graphAtom pathLookupPR [u₂,k₂] b₂
  let Γ₂ := L₂::P₂::(Γ.map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)
  change Derives B truth Γ₂ (pathExists i lt R k₂.succ r₂)
  have hP : Derives B truth Γ₂ P₂ := hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  have hb : Derives B truth Γ₂ (.row i b₂ false) := by
    have hN : Derives B truth Γ₂ (nodeChecks i lt k₂.succ u₂) := andLeft (andRight (andRight hP))
    exact nodeCheckElim i lt k₂.succ u₂ k₂ b₂ Γ₂ hN (theoremIn (pathLastLt lt hLt k₂)) (hyp List.mem_cons_self)
  let F := minRelBad i lt R (.var 0) (.var 1)
  let C := Formula.ex F
  have hd : Derives B truth Γ₂ (.disj C (.row i b₂ true)) :=
    theoremIn (leastRelAt i j lt eq R hB hi hR hN hj hLt hEq b₂)
  apply orElim hd
  · apply existsElim (hyp List.mem_cons_self : Derives B truth (C::Γ₂) C)
    simp only [pathExistsRename _ _ _ hR,hs]
    let k₃:=k₂.rename Nat.succ
    let r₃:=r₂.rename Nat.succ
    let a₃ : NTerm := .var 0
    let b₃ : NTerm := .var 1
    let u₃ : NTerm := .var 2
    let M₃ := minRelBad i lt R a₃ b₃
    let Γ₃ := M₃::(C::Γ₂).map (Formula.rename Nat.succ)
    change Derives B truth Γ₃ (pathExists i lt R k₃.succ r₃)
    apply withGraph parity pathExtendPR [u₃,a₃] rfl
    simp only [Γ₃,List.map_cons,graphBody,pathExistsRename _ _ _ hR,hs]
    unfold M₃
    rw [minRelBadRename _ _ _ hR]
    let k₄:=k₃.rename Nat.succ
    let r₄:=r₃.rename Nat.succ
    let v₄ : NTerm := .var 0
    let a₄ : NTerm := .var 1
    let b₄ : NTerm := .var 2
    let u₄ : NTerm := .var 3
    let M₄ := minRelBad i lt R a₄ b₄
    let G₄ := graphAtom pathExtendPR [u₄,a₄] v₄
    let Δ := G₄::M₄::((C::Γ₂).map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)
    change Derives B truth Δ (pathExists i lt R k₄.succ r₄)
    apply existsIntro v₄
    rw [pathExistsAt _ _ _ hR]
    let P₄ := pathRecord i lt R k₄.succ r₄ u₄
    let L₄ := graphAtom pathLookupPR [u₄,k₄] b₄
    have hP₄ : Derives B truth Δ P₄ := by
      have he : (P₂.rename Nat.succ).rename Nat.succ=P₄ := by
        unfold P₂
        rw [pathRecordRename _ _ _ hR,pathRecordRename _ _ _ hR,hs,hs]
        rfl
      rw [←he]
      apply hyp
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      refine ⟨P₂.rename Nat.succ,?_,rfl⟩
      apply List.mem_map.mpr
      exact ⟨P₂,by simp [Γ₂],rfl⟩
    have hL₄ : Derives B truth Δ L₄ := by
      have he : (L₂.rename Nat.succ).rename Nat.succ=L₄ := by unfold L₂; rw [graphRename,graphRename]; rfl
      rw [←he]
      apply hyp
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      refine ⟨L₂.rename Nat.succ,?_,rfl⟩
      apply List.mem_map.mpr
      exact ⟨L₂,by simp [Γ₂],rfl⟩
    apply useSequent [P₄,G₄,L₄,M₄] (pathAppendRecord parity i lt eq R hR hLt hEq r₄ u₄ a₄ b₄ v₄ k₄)
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=P₄
    · subst z; exact hP₄
    · have h:=hz.resolve_left he
      by_cases he' : z=L₄
      · subst z; exact hL₄
      · have hh : z=G₄ ∨ z=M₄ := by grind
        exact hyp (by simp only [Δ,List.mem_cons]; grind)
  · have hbad' : Derives B truth (.row i b₂ true::Γ₂) (.row i b₂ false) :=
      Candidates.ND.weaken (fun _ h=>List.mem_cons_of_mem _ h) hb
    exact contradiction (hyp List.mem_cons_self) hbad'

def relativePathTotal (parity : PRSource.GraphParity truth) (i j lt eq : Nat)
    (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hB : B.operator i=relationOperator i R) (hi : i<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (k r : NTerm) :
    StandardProof B truth [pathTotal i lt R k r] := by
  let F := pathTotal i lt R (.var 0) (r.rename Nat.succ)
  have he (x : NTerm) : F.at x=pathTotal i lt R x r := by
    unfold F Formula.at
    rw [pathTotalSubst _ _ _ hR,shiftCancel]; rfl
  have hStep : F.shiftParams.at (.var 0 : NTerm).succ=pathTotal i lt R (.var 0 : NTerm).succ (r.rename Nat.succ) := by
    unfold F Formula.shiftParams Formula.at
    rw [pathTotalRename _ _ _ hR,pathTotalSubst _ _ _ hR]
    cases r <;> rfl
  rw [←he]
  apply inductionTotal F k
  · rw [he]
    exact pathTotalZero parity i lt eq R hR hLt hEq r
  · rw [hStep]
    exact .weaken (by simp [Sequent.Sub,F]) (pathTotalStep parity i j lt eq R hR hB hi hN hj hLt hEq (.var 0) (r.rename Nat.succ))

#print axioms pathTotalZero
#print axioms pathTotalStep
#print axioms relativePathTotal
end ParameterFreeReaders.Buchholz.ID.ND
