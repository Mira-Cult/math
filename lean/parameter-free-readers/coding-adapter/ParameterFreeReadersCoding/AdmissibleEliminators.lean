import ParameterFreeReadersCoding.AdmissibleWitnessSource
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB
open PRSource (graphAtom graphRename graphBody)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp weaken)
variable {B : Bank}

def SourceWith.spec {M : NameAdmission} (history : PR 2) (p : PR 3) (i t : Nat) (Γ : List NamedTy)
    (hΓ : ∀ a∈Γ,a.localType) (C D : NamedTy) (hc : C.general) (hd : D.localType)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    (sub : SourceWith M B (runtimeTruth history p) (codedRuntimeSymbols i) Γ t (.all C)) :
    SourceWith M B (runtimeTruth history p) (codedRuntimeSymbols i) Γ (pack [5,t]) (C.instantiate D) := by
  intro names hnames ρ e k W
  let s := codedRuntimeSymbols i
  apply withGraph (runtimeParity history p) openFramePR [k] rfl
  simp only [List.map_cons,structuredGoodRename _ _ (instantiatedGeneral C D hc hd),envRosterShift _ _ hΓ,graphBody,evalOK_rename]
  let N := shiftPred ∘ names
  let R := shiftPred ∘ ρ
  let e' := e.rename Nat.succ
  let k' := k.rename Nat.succ
  let W' := W.shiftFamily
  let G := graphAtom openFramePR [k'] (.var 0)
  let H := structuredGood s (C.instantiate D) N R k' W'
  let E := envRoster (Γ.map (localPred s N R)) e' NTerm.var
  let Δ := G::H::E
  change Derives B (runtimeTruth history p) Δ (evalOK s (.num (pack [5,t])) e' k')
  have hG : Derives B (runtimeTruth history p) Δ G := hyp List.mem_cons_self
  have hH : Derives B (runtimeTruth history p) Δ H := hyp (by simp [Δ])
  let V := specWitness s D N R k' W'
  have hGood : Derives B (runtimeTruth history p) Δ (structuredGood s (.all C) N R (.var 0) V) := by
    apply useSequent [H,G] (openingGoodCore history p i C D hc hd N R k' (.var 0) W' hB hi)
    intro a ha
    by_cases he : a=H
    · subst a; exact hH
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      have h:=ha.resolve_left he; subst a; exact hG
  have hEval : Derives B (runtimeTruth history p) Δ (evalOK s (.num t) e' (.var 0)) := by
    apply useSequent _ (sub N (M.shift hnames) R e' (.var 0) V)
    intro g hg
    by_cases he : g=structuredGood s (.all C) N R (.var 0) V
    · subst g; exact hGood
    · have hm := (List.mem_cons.mp hg).resolve_left he
      exact hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  exact useBack [G] (specEvalBack history p i t hB hi e' k' (.var 0)) hEval
    (fun a ha=>by have e:=List.mem_singleton.mp ha; subst a; exact hG)

def SourceWith.appNonlocal {M : NameAdmission} (history : PR 2) (p : PR 3) (i f x : Nat) (Γ : List NamedTy)
    (hΓ : ∀ a∈Γ,a.localType) (A C : NamedTy) (ha : A.localType) (hc : C.general)
    (hn : ¬(NamedTy.arr A C).localType)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    (df : SourceWith M B (runtimeTruth history p) (codedRuntimeSymbols i) Γ f (.arr A C))
    (dx : SourceWith M B (runtimeTruth history p) (codedRuntimeSymbols i) Γ x A) :
    SourceWith M B (runtimeTruth history p) (codedRuntimeSymbols i) Γ (pack [3,f,x]) C := by
  intro names hnames ρ e k W
  let s := codedRuntimeSymbols i
  apply withGraph (runtimeParity history p) argFramePR [.num x,e,k] rfl
  simp only [List.map_cons,structuredGoodRename _ _ hc,envRosterShift _ _ hΓ,graphBody,evalOK_rename]
  let N := shiftPred ∘ names
  let R := shiftPred ∘ ρ
  let e' := e.rename Nat.succ
  let k' := k.rename Nat.succ
  let W' := W.shiftFamily
  let G := graphAtom argFramePR [.num x,e',k'] (.var 0)
  let H := structuredGood s C N R k' W'
  let E := envRoster (Γ.map (localPred s N R)) e' NTerm.var
  let Δ := G::H::E
  change Derives B (runtimeTruth history p) Δ (evalOK s (.num (pack [3,f,x])) e' k')
  have hG : Derives B (runtimeTruth history p) Δ G := hyp List.mem_cons_self
  have hH : Derives B (runtimeTruth history p) Δ H := hyp (by simp [Δ])
  let X := comp s (localPred s N R A) (.num x) e' NTerm.var
  have hX : Derives B (runtimeTruth history p) Δ X :=
    weaken (fun _ hm=>List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) (dx.localComp hΓ ha N (M.shift hnames) R e')
  let V := appWitness s A N R k' W'
  have hGood : Derives B (runtimeTruth history p) Δ (structuredGood s (.arr A C) N R (.var 0) V) := by
    apply useSequent [X,H,G] (argWitnessCore history p i x A C ha hc hn N R e' k' (.var 0) W' hB hi)
    intro a ha'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha'
    by_cases he : a=X
    · subst a; exact hX
    · have hh:=ha'.resolve_left he
      by_cases he' : a=H
      · subst a; exact hH
      · have h:=hh.resolve_left he'; subst a; exact hG
  have hEval : Derives B (runtimeTruth history p) Δ (evalOK s (.num f) e' (.var 0)) := by
    apply useSequent _ (df N (M.shift hnames) R e' (.var 0) V)
    intro g hg
    by_cases he : g=structuredGood s (.arr A C) N R (.var 0) V
    · subst g; exact hGood
    · have hm := (List.mem_cons.mp hg).resolve_left he
      exact hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  exact useBack [G] (appEvalBack history p i f x hB hi e' k' (.var 0)) hEval
    (fun a ha=>by have e:=List.mem_singleton.mp ha; subst a; exact hG)

#print axioms SourceWith.spec
#print axioms SourceWith.appNonlocal
end ParameterFreeReaders.Buchholz.ID.Candidates
