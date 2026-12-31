import ParameterFreeReadersCoding.OracleLateStage
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom graphRename graphBody)
open ParameterFreeReaders.PackedWords (lengthPR)
open Candidates (useSequent withGraph Guard)
open Candidates.ND (Derives hyp theoremIn andLeft andRight existsElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

abbrev CellTerms := List (NTerm×NTerm)

def CellTerms.subst (xs : CellTerms) (σ : Nat→NTerm) : CellTerms :=
  xs.map (fun (k,z)=>(k.subst σ,z.subst σ))

def CellTerms.rename (xs : CellTerms) (ρ : Nat→Nat) : CellTerms :=
  xs.subst (NTerm.var ∘ ρ)

def cellRoster (i lt : Nat) (R : Formula) (r : NTerm) (xs : CellTerms) : Sequent :=
  xs.map (fun (k,z)=>tableCell i lt R r k z)

def lookupRoster (u : NTerm) (xs : CellTerms) : Sequent :=
  xs.map (fun (k,z)=>graphAtom pathLookupPR [u,k] z)

def boundRoster (lt : Nat) (n : NTerm) (xs : CellTerms) : Sequent :=
  xs.map (fun (k,_)=>.arith lt [k,n] true)

def clauseRoster (lt : Nat) (Good : Formula) (u n : NTerm) (xs : CellTerms) : Sequent :=
  Good.at u::graphAtom lengthPR [u] n::lookupRoster u xs++boundRoster lt n xs

theorem cellRosterRename (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (r : NTerm) (xs : CellTerms) (ρ : Nat→Nat) :
    (cellRoster i lt R r xs).map (Formula.rename ρ)=
      cellRoster i lt R (r.rename ρ) (CellTerms.rename xs ρ) := by
  unfold cellRoster CellTerms.rename CellTerms.subst
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro x _
  rcases x with ⟨k,z⟩
  simp only [Function.comp_def,tableCellRename _ _ _ hR]
  change tableCell i lt R (r.rename ρ) (k.rename ρ) (z.rename ρ)=tableCell i lt R (r.rename ρ) (k.subst (NTerm.var ∘ ρ)) (z.subst (NTerm.var ∘ ρ))
  simp only [NTerm.rename_as_subst]

theorem cellKeysRename (xs : CellTerms) (ρ : Nat→Nat) :
    (xs.map Prod.fst).map (NTerm.rename ρ)=(CellTerms.rename xs ρ).map Prod.fst := by
  unfold CellTerms.rename CellTerms.subst
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro x _
  exact NTerm.rename_as_subst _ _

def boundSuccLift (lt : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (j k : NTerm) :
    StandardProof B truth [.arith lt [j,k.succ] true,.arith lt [j,k] false] := by
  apply guardedArithmetic [⟨lt,[j,k],true⟩] ⟨lt,[j,k.succ],true⟩
  intro e h
  have hh:=(hLt _ _).mp (h _ List.mem_cons_self)
  apply (hLt _ _).mpr
  change j.eval e<k.succ.eval e
  rw [NTerm.succ,NTerm.eval_add]; omega

/-- Evaluate any finite local table clause against the canonical
cells by exhibiting one actual late stage carrying all the required
entries. The clause proof is supplied at arbitrary numeral
substitutions, not as an unproved global truth predicate. -/
noncomputable def canonicalClauseReadback (parity : PRSource.GraphParity truth) (i j lt eq : Nat) (Good : Formula)
    (hGood : ∀ n∈Good.free,n=0)
    (hB : B.operator i=relationOperator i (oracleTableRel Good)) (hi : i<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (r : NTerm) (xs : CellTerms) (F : Formula)
    (clause : ∀ σ u n, Derives B truth (clauseRoster lt Good u n (xs.subst σ)) (F.subst σ)) :
    Derives B truth (.row i r false::graphAtom lengthPR [r] (.num 1)::cellRoster i lt (oracleTableRel Good) r xs) F := by
  let R:=oracleTableRel Good
  have hR : ∀ n∈R.free,n<2:=oracleTableRelScope Good hGood
  let Γ:=.row i r false::graphAtom lengthPR [r] (.num 1)::cellRoster i lt R r xs
  change Derives B truth Γ F
  apply withGraph parity (clauseBoundPR xs.length) (xs.map Prod.fst) (by simp)
  simp only [Γ,List.map_cons,graphBody,graphRename,Formula.rename,cellRosterRename _ _ _ hR,cellKeysRename]
  let r₁:=r.rename Nat.succ
  let xs₁:=CellTerms.rename xs Nat.succ
  let k : NTerm:=.var 0
  let G:=graphAtom (clauseBoundPR xs.length) (xs₁.map Prod.fst) k
  let Bad:=Formula.row i r₁ false
  let Root:=graphAtom lengthPR [r₁] (.num 1)
  let Γ₁:=G::Bad::Root::cellRoster i lt R r₁ xs₁
  change Derives B truth Γ₁ (F.rename Nat.succ)
  have hT : Derives B truth Γ₁ (branchTotal i lt R r₁ k.succ) := by
    apply useSequent [Bad] (relativeBranchTotal parity i j lt eq R hR hB hi hN hj hLt hEq r₁ k.succ)
    intro z hz; have e:=List.mem_singleton.mp hz; subst z
    exact hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  apply existsElim hT
  let r₂:=r₁.rename Nat.succ
  let xs₂:=CellTerms.rename xs₁ Nat.succ
  let k₂ : NTerm:=.var 1
  let u : NTerm:=.var 0
  let V:=branchValue i lt R r₂ k₂.succ u
  let G₂:=graphAtom (clauseBoundPR xs.length) (xs₂.map Prod.fst) k₂
  let Bad₂:=Formula.row i r₂ false
  let Root₂:=graphAtom lengthPR [r₂] (.num 1)
  let Δ:=V::G₂::Bad₂::Root₂::cellRoster i lt R r₂ xs₂
  unfold Γ₁ G Bad Root
  simp only [List.map_cons,graphRename,Formula.rename,cellRosterRename _ _ _ hR,cellKeysRename]
  change Derives B truth Δ ((F.rename Nat.succ).rename Nat.succ)
  have hV : Derives B truth Δ V := hyp List.mem_cons_self
  have hG₂ : Derives B truth Δ G₂ := hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  have hBad : Derives B truth Δ Bad₂ := hyp (by simp [Δ])
  have hRoot : Derives B truth Δ Root₂ := hyp (by simp [Δ])
  have hSame : xs₂.length=xs.length := by simp [xs₂,xs₁,CellTerms.rename,CellTerms.subst]
  have hGood' : Derives B truth Δ (Good.at u) := by
    apply useSequent [Bad₂,V] (oracleGoodAfter parity i j lt eq Good hGood hB hi hN hj hLt hEq r₂ k₂ u)
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases e:z=V
    · subst z; exact hV
    · have h:=hz.resolve_right e; subst z; exact hBad
  have hI:=oracleLateInvariant parity i j lt eq Good hGood hB hi hN hj hLt hEq r₂ k₂.succ u Δ hBad hRoot hV
  have hLen : Derives B truth Δ (graphAtom lengthPR [u] k₂.succ.succ) := andLeft hI
  have hAgree : Derives B truth Δ (tableAgreement i lt R r₂ k₂.succ u) := andRight hI
  have hBound (key : NTerm) (hk : key∈xs₂.map Prod.fst) :
      Derives B truth Δ (.arith lt [key,k₂.succ.succ] true) := by
    let C:=Formula.arith lt [key,k₂.succ] true
    have hc : Derives B truth Δ C := by
      have hD:=clauseBoundGuard (B:=B) parity lt hLt (xs₂.map Prod.fst) k₂ key hk
      have eG : graphAtom (clauseBoundPR (xs₂.map Prod.fst).length) (xs₂.map Prod.fst) k₂=G₂ := by
        unfold G₂
        rw [List.length_map,hSame]
      change StandardProof B truth [C,(graphAtom (clauseBoundPR (xs₂.map Prod.fst).length) (xs₂.map Prod.fst) k₂).neg] at hD
      rw [eG] at hD
      apply useSequent [G₂] hD
      intro z hz; have e:=List.mem_singleton.mp hz; subst z; exact hG₂
    apply useSequent [C] (boundSuccLift lt hLt key k₂.succ)
    intro z hz; have e:=List.mem_singleton.mp hz; subst z; exact hc
  have hLookup (key z : NTerm) (hm : (key,z)∈xs₂) :
      Derives B truth Δ (graphAtom pathLookupPR [u,key] z) := by
    have hCell : Derives B truth Δ (tableCell i lt R r₂ key z) := by
      apply hyp
      have he : tableCell i lt R r₂ key z∈cellRoster i lt R r₂ xs₂:=List.mem_map.mpr ⟨(key,z),hm,rfl⟩
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)))
    exact relativeCellLate i lt R hR r₂ k₂.succ u key z Δ hAgree (hBound _ (List.mem_map.mpr ⟨(key,z),hm,rfl⟩)) hCell
  let σ : Nat→NTerm := NTerm.var ∘ fun n=>n+2
  have eXs : xs₂=xs.subst σ := by
    unfold xs₂ xs₁ CellTerms.rename CellTerms.subst
    simp only [List.map_map]
    apply List.map_congr_left
    intro x _
    rcases x with ⟨k,z⟩
    simp only [Function.comp_def,NTerm.subst_rename,NTerm.subst_comp,←NTerm.rename_as_subst,NTerm.rename_comp]
    rfl
  have d:=clause σ u k₂.succ.succ
  rw [←eXs] at d
  have eF : F.subst σ=(F.rename Nat.succ).rename Nat.succ := by
    unfold σ
    rw [Formula.rename_comp,Formula.rename_as_subst]; rfl
  rw [eF] at d
  apply useSequent (clauseRoster lt Good u k₂.succ.succ xs₂) d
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
        exact cast (congrArg (Derives B truth Δ) (Classical.choose_spec (List.mem_map.mp hh)).2) d
      · have hr:=ha.resolve_left (by intro h; exact (h.resolve_left e).resolve_left e' |> hh)
        let e:=Classical.choose (List.mem_map.mp hr)
        have he:=Classical.choose_spec (List.mem_map.mp hr)
        have d:=hBound e.1 (List.mem_map.mpr ⟨e,he.1,rfl⟩)
        exact cast (congrArg (Derives B truth Δ) he.2) d

#print axioms canonicalClauseReadback
end ParameterFreeReaders.Buchholz.ID.ND
