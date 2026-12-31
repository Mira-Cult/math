import ParameterFreeReadersCoding.WitnessedEliminators
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB
open PRSource (graphAtom graphRename graphBody)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND
  (Derives hyp weaken orElim existsElim andLeft andRight contradiction)
variable {B : Bank}

theorem genEnvPreds (s : RuntimeSymbols) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (names ρ : Nat→Formula) (U : Formula) :
    (Γ.map (NamedTy.rename Nat.succ)).map (localPred s names (extendAssignment U ρ))=
      Γ.map (localPred s names ρ) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro a ha
  exact local_rename s names (extendAssignment U ρ) a (hΓ a ha) Nat.succ

def usePolyShape (history : PR 2) (p : PR 3) (i t : Nat) (e v : NTerm) (Δ : Sequent)
    (hg : Derives B (runtimeTruth history p) Δ (graphAtom polyValuePR [.num t,e] v)) :
    Derives B (runtimeTruth history p) Δ (.arith (codedRuntimeSymbols i).poly [v] true) := by
  apply useSequent [graphAtom polyValuePR [.num t,e] v] (polyShapeClause history p t e v)
  intro a ha; have h:=List.mem_singleton.mp ha; subst a; exact hg

/-- Every arithmetic witness of a negative polymorphic closure
candidate contradicts the actual finite proof schema for its body. -/
def genBadElim (history : PR 2) (p : PR 3) (i t : Nat) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (C : NamedTy) (_hc : C.general)
    (sub : WitnessedSource B (runtimeTruth history p) (codedRuntimeSymbols i) (Γ.map (NamedTy.rename Nat.succ)) t C)
    (names ρ : Nat→Formula) (e v : NTerm) (W : WitnessData) (Q : Formula) :
    let s:=codedRuntimeSymbols i
    let G:=graphAtom polyValuePR [.num t,e] v
    let E:=envRoster (Γ.map (localPred s names ρ)) e NTerm.var
    Derives B (runtimeTruth history p) (structuredBad s (.all C) names ρ v W::G::E) Q := by
  let s:=codedRuntimeSymbols i
  let G:=graphAtom polyValuePR [.num t,e] v
  let E:=envRoster (Γ.map (localPred s names ρ)) e NTerm.var
  change Derives B (runtimeTruth history p) (structuredBad s (.all C) names ρ v W::G::E) Q
  cases W with
  | dummy | arr _ _ _=>
    change Derives B (runtimeTruth history p) (.arith s.poly [v] false::G::E) Q
    exact contradiction (usePolyShape history p i t e v _ (hyp (by simp [G]))) (hyp List.mem_cons_self)
  | poly U K V=>
    rw [structuredPoly]
    let F := polyFailureBody s C names ρ v U K V
    let Bad := Formula.disj (.arith s.poly [v] false) (.ex F)
    let Δ := Bad::G::E
    change Derives B (runtimeTruth history p) Δ Q
    apply orElim (hyp List.mem_cons_self : Derives B (runtimeTruth history p) Δ Bad)
    · exact contradiction (usePolyShape history p i t e v _ (hyp (by simp [Δ,G]))) (hyp List.mem_cons_self)
    · apply existsElim (hyp List.mem_cons_self : Derives B (runtimeTruth history p) (.ex F::Δ) (.ex F))
      unfold Δ
      simp only [List.map_cons]
      unfold G E
      rw [graphRename,envRosterShift _ _ hΓ]
      let N := shiftPred ∘ names
      let R := shiftPred ∘ ρ
      let e' := e.rename Nat.succ
      let v' := v.rename Nat.succ
      let G' := graphAtom polyValuePR [.num t,e'] v'
      let E' := envRoster (Γ.map (localPred s N R)) e' NTerm.var
      let H := structuredGood s C N (extendAssignment (shiftPred U) R) (.var 0) V.shiftFamily
      let O := openOK s v' (.var 0)
      let F' := Formula.conj (read (shiftPred K) (.var 0)) (.conj H O.neg)
      let Δ' := F'::(Formula.ex F).rename Nat.succ::Bad.rename Nat.succ::G'::E'
      change Derives B (runtimeTruth history p) Δ' (Q.rename Nat.succ)
      have hF : Derives B (runtimeTruth history p) Δ' F' := hyp List.mem_cons_self
      have hH : Derives B (runtimeTruth history p) Δ' H := andLeft (andRight hF)
      have hO : Derives B (runtimeTruth history p) Δ' O.neg := andRight (andRight hF)
      have hG : Derives B (runtimeTruth history p) Δ' G' := hyp (by simp [Δ'])
      have hEval : Derives B (runtimeTruth history p) Δ' (evalOK s (.num t) e' (.var 0)) := by
        have d:=sub N (extendAssignment (shiftPred U) R) e' (.var 0) V.shiftFamily
        rw [genEnvPreds _ _ hΓ] at d
        apply useSequent (H::E') d
        intro a ha
        by_cases he : a=H
        · subst a; exact hH
        · have hm: a∈E':=(List.mem_cons.mp ha).resolve_left he
          exact hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))))
      have ho : Derives B (runtimeTruth history p) Δ' O :=
        useBack [G'] (polyOpenTransport history p i t e' v' (.var 0)) hEval
          (fun a ha=>by have e:=List.mem_singleton.mp ha; subst a; exact hG)
      exact contradiction ho hO

def WitnessedSource.gen (history : PR 2) (p : PR 3) (i t : Nat) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (C : NamedTy) (hc : C.general)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    (sub : WitnessedSource B (runtimeTruth history p) (codedRuntimeSymbols i) (Γ.map (NamedTy.rename Nat.succ)) t C) :
    WitnessedSource B (runtimeTruth history p) (codedRuntimeSymbols i) Γ (pack [4,t]) (.all C) := by
  intro names ρ e k W
  let s := codedRuntimeSymbols i
  apply withGraph (runtimeParity history p) polyValuePR [.num t,e] rfl
  simp only [List.map_cons,structuredGoodRename _ (.all C) hc,envRosterShift _ _ hΓ,graphBody,evalOK_rename]
  let N := shiftPred ∘ names
  let R := shiftPred ∘ ρ
  let e' := e.rename Nat.succ
  let k' := k.rename Nat.succ
  let V := W.shiftFamily
  let G := graphAtom polyValuePR [.num t,e'] (.var 0)
  let H := structuredGood s (.all C) N R k' V
  let E := envRoster (Γ.map (localPred s N R)) e' NTerm.var
  let Δ := G::H::E
  change Derives B (runtimeTruth history p) Δ (evalOK s (.num (pack [4,t])) e' k')
  have hG : Derives B (runtimeTruth history p) Δ G := hyp List.mem_cons_self
  have hH : Derives B (runtimeTruth history p) Δ H := hyp (by simp [Δ])
  have hCases:=structuredGoodElim s (.all C) hc N R (.var 0) k' V Δ hH
  have hRet : Derives B (runtimeTruth history p) Δ (retOK s (.var 0) k') := by
    apply orElim hCases
    · apply weaken _ (genBadElim history p i t Γ hΓ C hc sub N R e' (.var 0)
        (V.subst (argSub (.var 0))) (retOK s (.var 0) k'))
      intro a ha
      simp only [Δ,List.mem_cons] at ha ⊢
      rcases ha with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    · exact hyp List.mem_cons_self
  exact useBack [G] (genEvalBack history p i t hB hi e' k' (.var 0)) hRet
    (fun a ha=>by have e:=List.mem_singleton.mp ha; subst a; exact hG)

#print axioms genBadElim
#print axioms WitnessedSource.gen
end ParameterFreeReaders.Buchholz.ID.Candidates
