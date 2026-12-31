import ParameterFreeReadersCoding.WitnessedEliminators
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB
open PRSource (graphAtom graphRename graphBody)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND
  (Derives hyp weaken orElim existsElim andLeft andRight contradiction)
variable {B : Bank}

def useLamShape (history : PR 2) (p : PR 3) (i t : Nat) (e v : NTerm) (Δ : Sequent)
    (hg : Derives B (runtimeTruth history p) Δ (graphAtom lamValuePR [.num t,e] v)) :
    Derives B (runtimeTruth history p) Δ (.arith (codedRuntimeSymbols i).lambda [v] true) := by
  apply useSequent [graphAtom lamValuePR [.num t,e] v] (lamShapeClause history p t e v)
  intro a ha; have h:=List.mem_singleton.mp ha; subst a; exact hg

/-- Once the actual argument and continuation witnesses are exposed,
the body source proof, cons-environment graph, and lambda call
transition contradict the asserted bad call. -/
def lamBadBody (history : PR 2) (p : PR 3) (i t : Nat) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (A C : NamedTy) (ha : A.localType) (hc : C.general)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    (sub : WitnessedSource B (runtimeTruth history p) (codedRuntimeSymbols i) (A::Γ) t C)
    (names ρ : Nat→Formula) (e v a k : NTerm) (W : WitnessData) (Q : Formula) :
    let s:=codedRuntimeSymbols i
    let G:=graphAtom lamValuePR [.num t,e] v
    let E:=envRoster (Γ.map (localPred s names ρ)) e NTerm.var
    Derives B (runtimeTruth history p)
      (read (localPred s names ρ A) a::structuredGood s C names ρ k W::(callOK s v a k).neg::G::E) Q
    := by
  let s := codedRuntimeSymbols i
  let G := graphAtom lamValuePR [.num t,e] v
  let E := envRoster (Γ.map (localPred s names ρ)) e NTerm.var
  let M := read (localPred s names ρ A) a
  let H := structuredGood s C names ρ k W
  let O := callOK s v a k
  change Derives B (runtimeTruth history p) (M::H::O.neg::G::E) Q
  apply withGraph (runtimeParity history p) envConsPR [a,e] rfl
  simp only [List.map_cons,graphBody,Formula.neg_rename]
  let N := shiftPred ∘ names
  let R := shiftPred ∘ ρ
  let e' := e.rename Nat.succ
  let v' := v.rename Nat.succ
  let a' := a.rename Nat.succ
  let k' := k.rename Nat.succ
  let V := W.shiftFamily
  let M' := read (localPred s N R A) a'
  let H' := structuredGood s C N R k' V
  let O' := callOK s v' a' k'
  let G' := graphAtom lamValuePR [.num t,e'] v'
  let L := graphAtom envConsPR [a',e'] (.var 0)
  let E' := envRoster (Γ.map (localPred s N R)) e' NTerm.var
  have ho : O.rename Nat.succ=O' := by
    unfold O O'
    rw [Formula.rename_as_subst,callOK_subst]
    rfl
  -- Make explicit the syntactic transport of the old hypotheses.
  change Derives B (runtimeTruth history p)
    (L::M.rename Nat.succ::H.rename Nat.succ::(O.rename Nat.succ).neg::G.rename Nat.succ::E.map (Formula.rename Nat.succ))
    (Q.rename Nat.succ)
  unfold M H G E
  rw [localReadShift _ _ ha,structuredGoodRename _ _ hc,ho,graphRename,envRosterShift _ _ hΓ]
  let Δ := L::M'::H'::O'.neg::G'::E'
  change Derives B (runtimeTruth history p) Δ (Q.rename Nat.succ)
  have hL : Derives B (runtimeTruth history p) Δ L := hyp List.mem_cons_self
  have hM : Derives B (runtimeTruth history p) Δ M' := hyp (by simp [Δ])
  have hH : Derives B (runtimeTruth history p) Δ H' := hyp (by simp [Δ])
  have hO : Derives B (runtimeTruth history p) Δ O'.neg := hyp (by simp [Δ])
  have hG : Derives B (runtimeTruth history p) Δ G' := hyp (by simp [Δ])
  have hE : ∀ g∈E',Derives B (runtimeTruth history p) Δ g := by
    intro g hg; exact hyp (by simp [Δ,hg])
  have hEval : Derives B (runtimeTruth history p) Δ (evalOK s (.num t) (.var 0) k') := by
    apply useSequent _ (sub N R (.var 0) k' V)
    intro g hg
    by_cases he : g=H'
    · subst g; exact hH
    · have hm := (List.mem_cons.mp hg).resolve_left he
      exact extendRoster history p (localPred s N R A) (Γ.map (localPred s N R)) a' e' (.var 0) NTerm.var Δ hL hM hE g hm
  have hCall : Derives B (runtimeTruth history p) Δ O' := by
    apply useBack [G',L] (lamCallBack history p i t hB hi e' v' a' k' (.var 0)) hEval
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    by_cases he : g=G'
    · subst g; exact hG
    · have e:=hg.resolve_left he; subst g; exact hL
  exact contradiction hCall hO

def lamBadElim (history : PR 2) (p : PR 3) (i t : Nat) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (A C : NamedTy) (ha : A.localType) (hc : C.general) (hn : ¬(NamedTy.arr A C).localType)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    (sub : WitnessedSource B (runtimeTruth history p) (codedRuntimeSymbols i) (A::Γ) t C)
    (names ρ : Nat→Formula) (e v : NTerm) (W : WitnessData) (Q : Formula) :
    let s:=codedRuntimeSymbols i
    let G:=graphAtom lamValuePR [.num t,e] v
    let E:=envRoster (Γ.map (localPred s names ρ)) e NTerm.var
    Derives B (runtimeTruth history p) (structuredBad s (.arr A C) names ρ v W::G::E) Q := by
  let s:=codedRuntimeSymbols i
  let G:=graphAtom lamValuePR [.num t,e] v
  let E:=envRoster (Γ.map (localPred s names ρ)) e NTerm.var
  change Derives B (runtimeTruth history p) (structuredBad s (.arr A C) names ρ v W::G::E) Q
  have hb : localBool (.arr A C)=false := by
    cases he : localBool (.arr A C) with
    | false=>rfl
    | true=>exact False.elim (hn ((localBoolExact _).mp he))
  cases W with
  | dummy | poly _ _ _=>
    simp only [structuredBad,hb,Bool.false_eq_true,↓reduceIte]
    exact contradiction (useLamShape history p i t e v _ (hyp (by simp [G]))) (hyp List.mem_cons_self)
  | arr Arg K V=>
    rw [structuredArr _ _ _ hn]
    let F := arrFailureA s A C names ρ v Arg K V
    let Bad := Formula.disj (.arith s.lambda [v] false) (.ex F)
    let Δ := Bad::G::E
    change Derives B (runtimeTruth history p) Δ Q
    apply orElim (hyp List.mem_cons_self : Derives B (runtimeTruth history p) Δ Bad)
    · exact contradiction (useLamShape history p i t e v _ (hyp (by simp [Δ,G]))) (hyp List.mem_cons_self)
    · apply existsElim (hyp List.mem_cons_self : Derives B (runtimeTruth history p) (.ex F::Δ) (.ex F))
      let FK := arrFailureK s A C (shiftPred ∘ names) (shiftPred ∘ ρ) (v.rename Nat.succ) (.var 0)
        (shiftPred Arg) (shiftPred K) V.shiftFamily
      change Derives B (runtimeTruth history p) (.ex FK::(.ex F::Δ).map (Formula.rename Nat.succ)) (Q.rename Nat.succ)
      apply existsElim (hyp List.mem_cons_self : Derives B (runtimeTruth history p)
        (.ex FK::(.ex F::Δ).map (Formula.rename Nat.succ)) (.ex FK))
      simp only [List.map_cons]
      unfold Δ G E
      simp only [List.map_cons,graphRename,envRosterShift _ _ hΓ]
      let N := shiftPred ∘ (shiftPred ∘ names)
      let R := shiftPred ∘ (shiftPred ∘ ρ)
      let e' := (e.rename Nat.succ).rename Nat.succ
      let v' := (v.rename Nat.succ).rename Nat.succ
      let G' := graphAtom lamValuePR [.num t,e'] v'
      let E' := envRoster (Γ.map (localPred s N R)) e' NTerm.var
      let M := read (localPred s N R A) (.var 1)
      let H := structuredGood s C N R (.var 0) V.shiftFamily.shiftFamily
      let O := callOK s v' (.var 1) (.var 0)
      let Fail := Formula.conj (read (shiftPred (shiftPred Arg)) (.var 1))
        (.conj (read (shiftPred (shiftPred K)) (.var 0)) (.conj M (.conj H O.neg)))
      let Δ' := Fail::(Formula.ex FK).rename Nat.succ::((Formula.ex F).rename Nat.succ).rename Nat.succ::
        (Bad.rename Nat.succ).rename Nat.succ::G'::E'
      change Derives B (runtimeTruth history p) Δ' ((Q.rename Nat.succ).rename Nat.succ)
      have hF : Derives B (runtimeTruth history p) Δ' Fail := hyp List.mem_cons_self
      have hM : Derives B (runtimeTruth history p) Δ' M := andLeft (andRight (andRight hF))
      have hH : Derives B (runtimeTruth history p) Δ' H := andLeft (andRight (andRight (andRight hF)))
      have hO : Derives B (runtimeTruth history p) Δ' O.neg := andRight (andRight (andRight (andRight hF)))
      have hG : Derives B (runtimeTruth history p) Δ' G' := hyp (by simp [Δ'])
      apply useSequent (M::H::O.neg::G'::E') (lamBadBody history p i t Γ hΓ A C ha hc hB hi sub N R e' v' (.var 1) (.var 0)
        V.shiftFamily.shiftFamily ((Q.rename Nat.succ).rename Nat.succ))
      intro g hg
      simp only [List.mem_cons] at hg
      by_cases he : g=M
      · subst g; exact hM
      · have hh:=hg.resolve_left he
        by_cases he' : g=H
        · subst g; exact hH
        · have hh':=hh.resolve_left he'
          by_cases he'' : g=O.neg
          · subst g; exact hO
          · have hh'':=hh'.resolve_left he''
            by_cases heG : g=G'
            · subst g; exact hG
            · have hm:=hh''.resolve_left heG; exact hyp (by simp [Δ',hm])

def WitnessedSource.lamNonlocal (history : PR 2) (p : PR 3) (i t : Nat) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (A C : NamedTy) (ha : A.localType) (hc : C.general) (hn : ¬(NamedTy.arr A C).localType)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    (sub : WitnessedSource B (runtimeTruth history p) (codedRuntimeSymbols i) (A::Γ) t C) :
    WitnessedSource B (runtimeTruth history p) (codedRuntimeSymbols i) Γ (pack [2,t]) (.arr A C) := by
  intro names ρ e k W
  let s := codedRuntimeSymbols i
  apply withGraph (runtimeParity history p) lamValuePR [.num t,e] rfl
  simp only [List.map_cons,structuredGoodRename _ (.arr A C) ⟨ha,hc⟩,envRosterShift _ _ hΓ,graphBody,evalOK_rename]
  let N := shiftPred ∘ names
  let R := shiftPred ∘ ρ
  let e' := e.rename Nat.succ
  let k' := k.rename Nat.succ
  let V := W.shiftFamily
  let G := graphAtom lamValuePR [.num t,e'] (.var 0)
  let H := structuredGood s (.arr A C) N R k' V
  let E := envRoster (Γ.map (localPred s N R)) e' NTerm.var
  let Δ := G::H::E
  change Derives B (runtimeTruth history p) Δ (evalOK s (.num (pack [2,t])) e' k')
  have hG : Derives B (runtimeTruth history p) Δ G := hyp List.mem_cons_self
  have hH : Derives B (runtimeTruth history p) Δ H := hyp (by simp [Δ])
  have hCases:=structuredGoodElim s (.arr A C) ⟨ha,hc⟩ N R (.var 0) k' V Δ hH
  have hRet : Derives B (runtimeTruth history p) Δ (retOK s (.var 0) k') := by
    apply orElim hCases
    · apply weaken _ (lamBadElim history p i t Γ hΓ A C ha hc hn hB hi sub N R e' (.var 0)
        (V.subst (argSub (.var 0))) (retOK s (.var 0) k'))
      intro a ha'
      simp only [Δ,List.mem_cons] at ha' ⊢
      rcases ha' with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    · exact hyp List.mem_cons_self
  exact useBack [G] (lamEvalBack history p i t hB hi e' k' (.var 0)) hRet
    (fun a ha=>by have e:=List.mem_singleton.mp ha; subst a; exact hG)

#print axioms lamBadBody
#print axioms lamBadElim
#print axioms WitnessedSource.lamNonlocal
end ParameterFreeReaders.Buchholz.ID.Candidates
