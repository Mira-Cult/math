import ParameterFreeReadersCoding.WitnessedSource
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp weaken orLeft orRight orElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- Source proof schema with the named alias predicates fixed, while
ordinary type-parameter assignments and numerical stack witnesses
remain arbitrary. -/
def FixedWitnessedSource (B : Bank) (truth : Nat→List Nat→Bool) (s : RuntimeSymbols)
    (names : Nat→Formula) (Γ : List NamedTy) (t : Nat) (a : NamedTy) : Type :=
  ∀ (ρ : Nat→Formula) (e k : NTerm) (W : WitnessData),
    Derives B truth (structuredGood s a names ρ k W::envRoster (Γ.map (localPred s names ρ)) e NTerm.var)
      (evalOK s (.num t) e k)

/-- Exact two source-witness directions needed at a declaration.
The certificate contains actual finite ordinary-ID proof data; it
does not postulate a semantic candidate or its correctness. -/
structure AliasWitnessProof (B : Bank) (truth : Nat→List Nat→Bool) (s : RuntimeSymbols)
    (names : Nat→Formula) (i : Nat) (A : NamedTy) where
  witness : WitnessData
  complete : ∀ ρ, Derives B truth [(read (shiftPred (names i)) (.var 0)).neg]
    (structuredBad s A (shiftPred ∘ names) (shiftPred ∘ ρ) (.var 0) witness)
  sound : ∀ ρ v W Q, Derives B truth
    [read (shiftPred (names i)) v,structuredBad s A (shiftPred ∘ names) ρ v W] Q

/-- Folding a named general type requires the one explicitly
constructed arithmetic witness family for failed named membership. -/
def aliasFoldGood (s : RuntimeSymbols) (names : Nat→Formula) (i : Nat) (A : NamedTy)
    (C : AliasWitnessProof B truth s names i A) (ρ : Nat→Formula) (k : NTerm) (W : WitnessData) :
    Derives B truth [structuredGood s (.named i) names ρ k W]
      (structuredGood s A names ρ k C.witness) := by
  apply structuredGoodIntro
  simp only [List.map_cons,List.map_nil,structuredGoodRename _ (.named i) (by trivial)]
  let N := shiftPred ∘ names
  let R := shiftPred ∘ ρ
  let k' := k.rename Nat.succ
  let H := structuredGood s (.named i) N R k' W.shiftFamily
  let D := (read (N i) (.var 0)).neg
  let G := structuredBad s A N R (.var 0) C.witness
  let Ret := retOK s (.var 0) k'
  let d := structuredGoodElim (B:=B) (truth:=truth) s (.named i) (by trivial) N R (.var 0) k' W.shiftFamily [H]
    (hyp List.mem_cons_self)
  change Derives B truth [H] (.disj D Ret) at d
  change Derives B truth [H] (.disj G Ret)
  apply orElim d
  · apply orLeft
    exact weaken (by intro f hf; have he:=List.mem_singleton.mp hf; subst f; exact List.mem_cons_self)
      (C.complete ρ)
  · exact orRight (hyp List.mem_cons_self)

/-- Unfolding an alias uses arbitrary supplied bad witnesses: any
such witness is incompatible with membership in the named row. -/
def aliasUnfoldGood (s : RuntimeSymbols) (names : Nat→Formula) (i : Nat) (A : NamedTy) (ha : A.general)
    (C : AliasWitnessProof B truth s names i A) (ρ : Nat→Formula) (k : NTerm) (W : WitnessData) :
    Derives B truth [structuredGood s A names ρ k W]
      (structuredGood s (.named i) names ρ k .dummy) := by
  apply structuredGoodIntro
  simp only [List.map_cons,List.map_nil,structuredGoodRename _ _ ha]
  let N := shiftPred ∘ names
  let R := shiftPred ∘ ρ
  let k' := k.rename Nat.succ
  let V := W.shiftFamily
  let H := structuredGood s A N R k' V
  let D := read (N i) (.var 0)
  let Ret := retOK s (.var 0) k'
  let G := structuredBad s A N R (.var 0) (V.subst (argSub (.var 0)))
  change Derives B truth [H] (.disj D.neg Ret)
  apply orElim (em [H] D)
  · let Γ := [D,H]
    have hCases:=structuredGoodElim (B:=B) (truth:=truth) s A ha N R (.var 0) k' V Γ (hyp (List.mem_cons_of_mem _ List.mem_cons_self))
    apply orElim hCases
    · apply weaken _ (C.sound R (.var 0) (V.subst (argSub (.var 0))) (.disj D.neg Ret))
      intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      change z∈G::D::H::[]
      rcases hz with rfl|rfl
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_self
    · exact orRight (hyp List.mem_cons_self)
  · exact orLeft (hyp List.mem_cons_self)

def FixedWitnessedSource.foldAlias {s : RuntimeSymbols} {names : Nat→Formula} {Γ : List NamedTy} {t i : Nat} {A : NamedTy}
    (C : AliasWitnessProof B truth s names i A)
    (d : FixedWitnessedSource B truth s names Γ t A) :
    FixedWitnessedSource B truth s names Γ t (.named i) := by
  intro ρ e k W
  let H := structuredGood s (.named i) names ρ k W
  let E := envRoster (Γ.map (localPred s names ρ)) e NTerm.var
  have hG : Derives B truth (H::E) (structuredGood s A names ρ k C.witness) :=
    weaken (by intro a ha; have e:=List.mem_singleton.mp ha; subst a; exact List.mem_cons_self)
      (aliasFoldGood s names i A C ρ k W)
  apply useSequent _ (d ρ e k C.witness)
  intro a ha
  by_cases he : a=structuredGood s A names ρ k C.witness
  · subst a; exact hG
  · exact hyp (List.mem_cons_of_mem _ ((List.mem_cons.mp ha).resolve_left he))

def FixedWitnessedSource.unfoldAlias {s : RuntimeSymbols} {names : Nat→Formula} {Γ : List NamedTy} {t i : Nat} {A : NamedTy}
    (ha : A.general) (C : AliasWitnessProof B truth s names i A)
    (d : FixedWitnessedSource B truth s names Γ t (.named i)) :
    FixedWitnessedSource B truth s names Γ t A := by
  intro ρ e k W
  let H := structuredGood s A names ρ k W
  let E := envRoster (Γ.map (localPred s names ρ)) e NTerm.var
  have hG : Derives B truth (H::E) (structuredGood s (.named i) names ρ k .dummy) :=
    weaken (by intro a ha; have e:=List.mem_singleton.mp ha; subst a; exact List.mem_cons_self)
      (aliasUnfoldGood s names i A ha C ρ k W)
  apply useSequent _ (d ρ e k .dummy)
  intro a ha'
  by_cases he : a=structuredGood s (.named i) names ρ k .dummy
  · subst a; exact hG
  · exact hyp (List.mem_cons_of_mem _ ((List.mem_cons.mp ha').resolve_left he))

#print axioms FixedWitnessedSource.foldAlias
#print axioms FixedWitnessedSource.unfoldAlias
end ParameterFreeReaders.Buchholz.ID.Candidates
