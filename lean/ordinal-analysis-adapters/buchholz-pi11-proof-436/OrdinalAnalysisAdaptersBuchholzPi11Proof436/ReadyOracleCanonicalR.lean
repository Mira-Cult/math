import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleLateR
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
open ReadyProof
open ParameterFreeReaders.PackedWords (lengthPR)
variable {B:Bank}
noncomputable def canonicalClauseReadbackR (history:PR 2)(op:PR 3)(C:RelativeReady B history op)(parity:PRSource.GraphParity (runtimeTruth history op)) (i j : Nat) (Good : Formula)
    (hGood : ∀ n∈Good.free,n=0)
    (hB : B.operator i=relationOperator i (oracleTableRel Good)) (hi : i<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j ltSymbol) (hj : j<B.operators.length)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (r : NTerm) (xs : CellTerms) (F : Formula)
    (clause : ∀ σ u n, ReadyProof.D B history op (clauseRoster ltSymbol Good u n (xs.subst σ)) (F.subst σ)) :
    ReadyProof.D B history op (.row i r false::graphAtom lengthPR [r] (.num 1)::cellRoster i ltSymbol (oracleTableRel Good) r xs) F := by
  let R:=oracleTableRel Good
  have hR : ∀ n∈R.free,n<2:=oracleTableRelScope Good hGood
  let Γ:=.row i r false::graphAtom lengthPR [r] (.num 1)::cellRoster i ltSymbol R r xs
  change ReadyProof.D B history op Γ F
  apply ReadyProof.withGraph parity (clauseBoundPR xs.length) (xs.map Prod.fst) (by simp)
  simp only [Γ,List.map_cons,graphBody,graphRename,Formula.rename,cellRosterRename _ _ _ hR,cellKeysRename]
  let r₁:=r.rename Nat.succ
  let xs₁:=CellTerms.rename xs Nat.succ
  let k : NTerm:=.var 0
  let G:=graphAtom (clauseBoundPR xs.length) (xs₁.map Prod.fst) k
  let Bad:=Formula.row i r₁ false
  let Root:=graphAtom lengthPR [r₁] (.num 1)
  let Γ₁:=G::Bad::Root::cellRoster i ltSymbol R r₁ xs₁
  change ReadyProof.D B history op Γ₁ (F.rename Nat.succ)
  have hT : ReadyProof.D B history op Γ₁ (branchTotal i ltSymbol R r₁ k.succ) := by
    apply ReadyProof.useSequent [Bad] (C.branchTotal parity i j R hR hB hi hN hj hLt hEq r₁ k.succ)
    intro z hz; have e:=List.mem_singleton.mp hz; subst z
    exact ReadyProof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  apply ReadyProof.existsElim hT
  let r₂:=r₁.rename Nat.succ
  let xs₂:=CellTerms.rename xs₁ Nat.succ
  let k₂ : NTerm:=.var 1
  let u : NTerm:=.var 0
  let V:=branchValue i ltSymbol R r₂ k₂.succ u
  let G₂:=graphAtom (clauseBoundPR xs.length) (xs₂.map Prod.fst) k₂
  let Bad₂:=Formula.row i r₂ false
  let Root₂:=graphAtom lengthPR [r₂] (.num 1)
  let Δ:=V::G₂::Bad₂::Root₂::cellRoster i ltSymbol R r₂ xs₂
  unfold Γ₁ G Bad Root
  simp only [List.map_cons,graphRename,Formula.rename,cellRosterRename _ _ _ hR,cellKeysRename]
  change ReadyProof.D B history op Δ ((F.rename Nat.succ).rename Nat.succ)
  have hV : ReadyProof.D B history op Δ V := ReadyProof.hyp List.mem_cons_self
  have hG₂ : ReadyProof.D B history op Δ G₂ := ReadyProof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  have hBad : ReadyProof.D B history op Δ Bad₂ := ReadyProof.hyp (by simp [Δ])
  have hRoot : ReadyProof.D B history op Δ Root₂ := ReadyProof.hyp (by simp [Δ])
  have hSame : xs₂.length=xs.length := by simp [xs₂,xs₁,CellTerms.rename,CellTerms.subst]
  have hGood' : ReadyProof.D B history op Δ (Good.at u) := by
    apply ReadyProof.useSequent [Bad₂,V] (oracleGoodAfterR history op C parity i j Good hGood hB hi hN hj hLt hEq r₂ k₂ u)
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases e:z=V
    · subst z; exact hV
    · have h:=hz.resolve_right e; subst z; exact hBad
  have hI:=oracleLateInvariantR history op C parity i j Good hGood hB hi hN hj hLt hEq r₂ k₂.succ u Δ hBad hRoot hV
  have hLen : ReadyProof.D B history op Δ (graphAtom lengthPR [u] k₂.succ.succ) := ReadyProof.andLeft hI
  have hAgree : ReadyProof.D B history op Δ (tableAgreement i ltSymbol R r₂ k₂.succ u) := ReadyProof.andRight hI
  have hBound (key : NTerm) (hk : key∈xs₂.map Prod.fst) :
      ReadyProof.D B history op Δ (.arith ltSymbol [key,k₂.succ.succ] true) := by
    let C:=Formula.arith ltSymbol [key,k₂.succ] true
    have hc : ReadyProof.D B history op Δ C := by
      have hD:=wrapS (clauseBoundGuard (B:=B) parity ltSymbol hLt (xs₂.map Prod.fst) k₂ key hk) (PRAReady.clauseBoundGuard parity hLt (xs₂.map Prod.fst) k₂ key hk)
      have eG : graphAtom (clauseBoundPR (xs₂.map Prod.fst).length) (xs₂.map Prod.fst) k₂=G₂ := by
        unfold G₂
        rw [List.length_map,hSame]
      change ReadyProof.S B history op [C,(graphAtom (clauseBoundPR (xs₂.map Prod.fst).length) (xs₂.map Prod.fst) k₂).neg] at hD
      rw [eG] at hD
      apply ReadyProof.useSequent [G₂] hD
      intro z hz; have e:=List.mem_singleton.mp hz; subst z; exact hG₂
    apply ReadyProof.useSequent [C] (wrapS (boundSuccLift ltSymbol hLt key k₂.succ) (PRAReady.boundSuccLift hLt key k₂.succ))
    intro z hz; have e:=List.mem_singleton.mp hz; subst z; exact hc
  have hLookup (key z : NTerm) (hm : (key,z)∈xs₂) :
      ReadyProof.D B history op Δ (graphAtom pathLookupPR [u,key] z) := by
    have hCell : ReadyProof.D B history op Δ (tableCell i ltSymbol R r₂ key z) := by
      apply ReadyProof.hyp
      have he : tableCell i ltSymbol R r₂ key z∈cellRoster i ltSymbol R r₂ xs₂:=List.mem_map.mpr ⟨(key,z),hm,rfl⟩
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)))
    exact C.cellLate i R hR r₂ k₂.succ u key z Δ hAgree (hBound _ (List.mem_map.mpr ⟨(key,z),hm,rfl⟩)) hCell
  let σ : Nat→NTerm := NTerm.var ∘ fun n=>n+2
  have eXs : xs₂=xs.subst σ := by
    unfold xs₂ xs₁ CellTerms.rename CellTerms.subst
    simp only [List.map_map]
    apply List.map_congr_left
    intro x _
    rcases x with ⟨k,z⟩
    simp only [Function.comp_def,NTerm.subst_comp]
    rfl
  have d:=clause σ u k₂.succ.succ
  rw [←eXs] at d
  have eF : F.subst σ=(F.rename Nat.succ).rename Nat.succ := by
    unfold σ
    rw [Formula.rename_comp,Formula.rename_as_subst]; rfl
  rw [eF] at d
  apply ReadyProof.useSequent (clauseRoster ltSymbol Good u k₂.succ.succ xs₂) d
  intro a ha
  simp only [clauseRoster,List.mem_cons,List.mem_append] at ha
  by_cases e:a=Good.at u
  · subst a; exact hGood'
  · by_cases e':a=graphAtom lengthPR [u] k₂.succ.succ
    · subst a; exact hLen
    · by_cases hh:a∈lookupRoster u xs₂
      · let e := Classical.choose (List.mem_map.mp hh)
        have he := Classical.choose_spec (List.mem_map.mp hh)
        have d:=hLookup e.1 e.2 he.1
        -- projection of membership and image equality supplied by finite roster choice
        exact cast (congrArg (ReadyProof.D B history op Δ) (Classical.choose_spec (List.mem_map.mp hh)).2) d
      · have hr:=ha.resolve_left (by intro h; exact (h.resolve_left e).resolve_left e' |> hh)
        let e:=Classical.choose (List.mem_map.mp hr)
        have he:=Classical.choose_spec (List.mem_map.mp hr)
        have d:=hBound e.1 (List.mem_map.mpr ⟨e,he.1,rfl⟩)
        exact cast (congrArg (ReadyProof.D B history op Δ) he.2) d

noncomputable def oracleCanonicalClauseR (history:PR 2)(op:PR 3)(C:RelativeReady B history op)(parity:PRSource.GraphParity (runtimeTruth history op)) (i j : Nat)
    (cs : List OracleClause) (c : OracleClause) (hc : c∈cs)
    (hB : B.operator i=relationOperator i (oracleTableRel (oracleGood ltSymbol eqSymbol cs))) (hi : i<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j ltSymbol) (hj : j<B.operators.length)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (r : NTerm) (τ : Nat→NTerm) :
    ReadyProof.D B history op (.row i r false::graphAtom lengthPR [r] (.num 1)::
      cellRoster i ltSymbol (oracleTableRel (oracleGood ltSymbol eqSymbol cs)) r (c.cells.subst τ)) (c.result.subst τ) := by
  let Good:=oracleGood ltSymbol eqSymbol cs
  apply canonicalClauseReadbackR history op C parity i j Good (oracleGoodScope _ _ _) hB hi hN hj hLt hEq r
  intro σ u n
  have ec : (c.cells.subst τ).subst σ=c.cells.subst (fun i=>(τ i).subst σ) := by
    unfold CellTerms.subst
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    rcases x with ⟨k,z⟩
    simp only [Function.comp_def,NTerm.subst_comp]
  rw [ec,Formula.subst_comp]
  let S:=c.cells.subst (fun i=>(τ i).subst σ)
  let Γ:=clauseRoster ltSymbol Good u n S
  change ReadyProof.D B history op Γ (c.result.subst (fun i=>(τ i).subst σ))
  have hG : ReadyProof.D B history op Γ (Good.at u) := ReadyProof.hyp (List.mem_append.mpr (Or.inl List.mem_cons_self))
  have hLen : ReadyProof.D B history op Γ (graphAtom lengthPR [u] n) :=
    ReadyProof.hyp (List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ List.mem_cons_self)))
  apply checkClauseElimR history op c u n _ Γ (oracleGoodClauseElimR history op cs u n Γ hG hLen c hc)
  intro f hf
  apply ReadyProof.hyp
  rcases List.mem_append.mp hf with h|h
  · exact List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
  · exact List.mem_append.mpr (Or.inr h)


#print axioms canonicalClauseReadbackR
#print axioms oracleCanonicalClauseR
end ParameterFreeReaders.Buchholz.ID.ND
