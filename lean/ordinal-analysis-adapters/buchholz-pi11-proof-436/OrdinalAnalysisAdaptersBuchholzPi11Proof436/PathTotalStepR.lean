import OrdinalAnalysisAdaptersBuchholzPi11Proof436.PathAppendRecordR
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RelativeLeastChildReady
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyRelativeBranchInvariantR
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge PRSource
open Candidates (runtimeTruth ltSymbol eqSymbol)
variable {B : Bank}
def pathTotalStepR (history : PR 2) (op : PR 3) (parity : PRSource.GraphParity (runtimeTruth history op)) (i j : Nat)
    (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hB : B.operator i=relationOperator i R) (hi : i<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j ltSymbol) (hj : j<B.operators.length)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y)
    (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y) (k r : NTerm) :
    ReadyProof.D B history op [pathTotal i ltSymbol R k r] (pathTotal i ltSymbol R k.succ r) := by
  apply ReadyProof.impIntro
  let Bad := Formula.row i r false
  let Old := pathTotal i ltSymbol R k r
  let Γ := [Bad,Old]
  change ReadyProof.D B history op Γ (pathExists i ltSymbol R k.succ r)
  have d : ReadyProof.D B history op Γ (pathExists i ltSymbol R k r) := ReadyProof.impElim (ReadyProof.hyp (List.mem_cons_of_mem _ List.mem_cons_self) : ReadyProof.D B history op Γ Old) (ReadyProof.hyp List.mem_cons_self)
  apply ReadyProof.existsElim d
  simp only [Γ,List.map_cons,List.map_nil,pathExistsRename _ _ _ hR]
  let k₁:=k.rename Nat.succ
  let r₁:=r.rename Nat.succ
  let u₁ : NTerm := .var 0
  let P₁ := pathRecord i ltSymbol R k₁.succ r₁ u₁
  let Γ₁ := P₁::Γ.map (Formula.rename Nat.succ)
  have hs (x : NTerm) : x.succ.rename Nat.succ=(x.rename Nat.succ).succ := by cases x <;> rfl
  rw [hs]
  change ReadyProof.D B history op Γ₁ (pathExists i ltSymbol R k₁.succ r₁)
  apply ReadyProof.withGraph parity pathLookupPR [u₁,k₁] rfl
  simp only [Γ₁,List.map_cons,graphBody,pathExistsRename _ _ _ hR,hs]
  unfold P₁
  rw [pathRecordRename _ _ _ hR,hs]
  let k₂:=k₁.rename Nat.succ
  let r₂:=r₁.rename Nat.succ
  let u₂ : NTerm := .var 1
  let b₂ : NTerm := .var 0
  let P₂ := pathRecord i ltSymbol R k₂.succ r₂ u₂
  let L₂ := graphAtom pathLookupPR [u₂,k₂] b₂
  let Γ₂ := L₂::P₂::(Γ.map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)
  change ReadyProof.D B history op Γ₂ (pathExists i ltSymbol R k₂.succ r₂)
  have hP : ReadyProof.D B history op Γ₂ P₂ := ReadyProof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  have hb : ReadyProof.D B history op Γ₂ (.row i b₂ false) := by
    have hN : ReadyProof.D B history op Γ₂ (nodeChecks i ltSymbol k₂.succ u₂) := ReadyProof.andLeft (ReadyProof.andRight (ReadyProof.andRight hP))
    let hlt : ReadyProof.D B history op Γ₂ (.arith ltSymbol [k₂,k₂.succ] true) := ReadyProof.theoremIn (ReadyProof.wrapS (pathLastLt ltSymbol hLt k₂) (Candidates.PRAReady.pathLastLt hLt k₂))
    let hh : ReadyProof.D B history op Γ₂ L₂ := ReadyProof.hyp List.mem_cons_self
    exact ReadyProof.wrap (nodeCheckElim i ltSymbol k₂.succ u₂ k₂ b₂ Γ₂ hN.val hlt.val hh.val)
      (nodeCheckElim_ready history op i k₂.succ u₂ k₂ b₂ Γ₂ hN.val hlt.val hh.val hN.property hlt.property hh.property)
  let F := minRelBad i ltSymbol R (.var 0) (.var 1)
  let C := Formula.ex F
  have hd : ReadyProof.D B history op Γ₂ (.disj C (.row i b₂ true)) :=
    ReadyProof.theoremIn (ReadyProof.wrapS (leastRelAt i j ltSymbol eqSymbol R hB hi hR hN hj hLt hEq b₂) (leastRelAt_ready history op i j R hB hi hR hN hj hLt hEq b₂))
  apply ReadyProof.orElim hd
  · apply ReadyProof.existsElim (ReadyProof.hyp List.mem_cons_self : ReadyProof.D B history op (C::Γ₂) C)
    simp only [pathExistsRename _ _ _ hR,hs]
    let k₃:=k₂.rename Nat.succ
    let r₃:=r₂.rename Nat.succ
    let a₃ : NTerm := .var 0
    let b₃ : NTerm := .var 1
    let u₃ : NTerm := .var 2
    let M₃ := minRelBad i ltSymbol R a₃ b₃
    let Γ₃ := M₃::(C::Γ₂).map (Formula.rename Nat.succ)
    change ReadyProof.D B history op Γ₃ (pathExists i ltSymbol R k₃.succ r₃)
    apply ReadyProof.withGraph parity pathExtendPR [u₃,a₃] rfl
    simp only [Γ₃,List.map_cons,graphBody,pathExistsRename _ _ _ hR,hs]
    unfold M₃
    rw [minRelBadRename _ _ _ hR]
    let k₄:=k₃.rename Nat.succ
    let r₄:=r₃.rename Nat.succ
    let v₄ : NTerm := .var 0
    let a₄ : NTerm := .var 1
    let b₄ : NTerm := .var 2
    let u₄ : NTerm := .var 3
    let M₄ := minRelBad i ltSymbol R a₄ b₄
    let G₄ := graphAtom pathExtendPR [u₄,a₄] v₄
    let Δ := G₄::M₄::((C::Γ₂).map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)
    change ReadyProof.D B history op Δ (pathExists i ltSymbol R k₄.succ r₄)
    apply ReadyProof.existsIntro v₄
    rw [pathExistsAt _ _ _ hR]
    let P₄ := pathRecord i ltSymbol R k₄.succ r₄ u₄
    let L₄ := graphAtom pathLookupPR [u₄,k₄] b₄
    have hP₄ : ReadyProof.D B history op Δ P₄ := by
      have he : (P₂.rename Nat.succ).rename Nat.succ=P₄ := by
        unfold P₂
        rw [pathRecordRename _ _ _ hR,pathRecordRename _ _ _ hR,hs,hs]
        rfl
      rw [←he]
      apply ReadyProof.hyp
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      refine ⟨P₂.rename Nat.succ,?_,rfl⟩
      apply List.mem_map.mpr
      exact ⟨P₂,by simp [Γ₂],rfl⟩
    have hL₄ : ReadyProof.D B history op Δ L₄ := by
      have he : (L₂.rename Nat.succ).rename Nat.succ=L₄ := by unfold L₂; rw [graphRename,graphRename]; rfl
      rw [←he]
      apply ReadyProof.hyp
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      refine ⟨L₂.rename Nat.succ,?_,rfl⟩
      apply List.mem_map.mpr
      exact ⟨L₂,by simp [Γ₂],rfl⟩
    apply ReadyProof.useSequent [P₄,G₄,L₄,M₄] (pathAppendRecordR history op parity i R hR hLt hEq r₄ u₄ a₄ b₄ v₄ k₄)
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=P₄
    · subst z; exact hP₄
    · have h:=hz.resolve_left he
      by_cases he' : z=L₄
      · subst z; exact hL₄
      · have hh : z=G₄ ∨ z=M₄ := by grind
        exact ReadyProof.hyp (by simp only [Δ,List.mem_cons]; grind)
  · have hbad' : ReadyProof.D B history op (.row i b₂ true::Γ₂) (.row i b₂ false) :=
      ReadyProof.weaken (fun _ h=>List.mem_cons_of_mem _ h) hb
    exact ReadyProof.contradiction (ReadyProof.hyp List.mem_cons_self) hbad'


#print axioms pathTotalStepR
end ParameterFreeReaders.Buchholz.ID.ND
