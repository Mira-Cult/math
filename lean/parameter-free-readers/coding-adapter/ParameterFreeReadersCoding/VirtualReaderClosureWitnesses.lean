import ParameterFreeReadersCoding.VirtualReaderClosureRecursion
import ParameterFreeReadersCoding.AdmissibleEliminators
import ParameterFreeReadersCoding.AdmissibleLambda
import ParameterFreeReadersCoding.AdmissibleLocalRules
import ParameterFreeReadersCoding.AdmissibleGen
import ParameterFreeReadersCoding.AdmissiblePositive
import ParameterFreeReadersCoding.AdmissibleConfig
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates.Closure
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates

section
open ParameterFreeReaders Aperture.Bridge Aperture.KB
open PRSource (graphAtom graphRename graphBody)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp weaken)
variable {B : Bank}
def SourceWith.spec {M : NameAdmission} (history : PR 2) (p : PR 3) (i t : Nat) (Γ : List NamedTy)
    (hΓ : ∀ a∈Γ,a.localType) (C D : NamedTy) (hc : C.general) (hd : D.localType)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length)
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
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length)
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
end


section
open ParameterFreeReaders Aperture.Bridge Aperture.KB
open PRSource (graphAtom graphRename graphBody)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND
variable {B : Bank}
def lamBadBodyWith {Adm : NameAdmission} (history : PR 2) (p : PR 3) (i t : Nat) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (A C : NamedTy) (ha : A.localType) (hc : C.general)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length)
    (sub : SourceWith Adm B (runtimeTruth history p) (codedRuntimeSymbols i) (A::Γ) t C)
    (names : Nat→Formula) (hnames : Adm.holds names) (ρ : Nat→Formula) (e v a k : NTerm) (W : WitnessData) (Q : Formula) :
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
    apply useSequent _ (sub N (Adm.shift hnames) R (.var 0) k' V)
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
def lamBadElimWith {Adm : NameAdmission} (history : PR 2) (p : PR 3) (i t : Nat) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (A C : NamedTy) (ha : A.localType) (hc : C.general) (hn : ¬(NamedTy.arr A C).localType)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length)
    (sub : SourceWith Adm B (runtimeTruth history p) (codedRuntimeSymbols i) (A::Γ) t C)
    (names : Nat→Formula) (hnames : Adm.holds names) (ρ : Nat→Formula) (e v : NTerm) (W : WitnessData) (Q : Formula) :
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
      apply useSequent (M::H::O.neg::G'::E') (lamBadBodyWith history p i t Γ hΓ A C ha hc hB hi sub N (Adm.shift (Adm.shift hnames)) R e' v' (.var 1) (.var 0)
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
def SourceWith.lamNonlocal {Adm : NameAdmission} (history : PR 2) (p : PR 3) (i t : Nat) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (A C : NamedTy) (ha : A.localType) (hc : C.general) (hn : ¬(NamedTy.arr A C).localType)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length)
    (sub : SourceWith Adm B (runtimeTruth history p) (codedRuntimeSymbols i) (A::Γ) t C) :
    SourceWith Adm B (runtimeTruth history p) (codedRuntimeSymbols i) Γ (pack [2,t]) (.arr A C) := by
  intro names hnames ρ e k W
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
    · apply weaken _ (lamBadElimWith history p i t Γ hΓ A C ha hc hn hB hi sub N (Adm.shift hnames) R e' (.var 0)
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
end


section
open ParameterFreeReaders Aperture.Bridge Aperture.KB Numeric
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp weaken)
variable {B : Bank}
def SourceWith.localLam {M : NameAdmission} (history : PR 2) (p : PR 3) (i t : Nat) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (A C : NamedTy) (ha : A.localType) (hc : C.localType)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length)
    (sub : SourceWith M B (runtimeTruth history p) (codedRuntimeSymbols i) (A::Γ) t C) :
    SourceWith M B (runtimeTruth history p) (codedRuntimeSymbols i) Γ (pack [2,t]) (.arr A C) :=
  SourceWith.fromLocal ⟨ha,hc⟩ (fun names hnames U e=>by
    let s:=codedRuntimeSymbols i
    let hΓ' : ∀ a∈A::Γ,a.localType := by
      intro a h; rcases List.mem_cons.mp h with rfl|h; exact ha; exact hΓ a h
    have hBody:=bodyHypFrom history p i t (localPred s names U A) (localPred s names U C) (Γ.map (localPred s names U)) e NTerm.var
      (fun e' ρ'=>sub.localCompParams hΓ' hc names hnames U e' ρ')
    apply useSequent _ (lambdaFundamentalCore history p i t (localPred s names U A) (localPred s names U C) e NTerm.var hB hi)
    intro a h; have he:=List.mem_singleton.mp h; subst a; exact hBody)
def SourceWith.localApp {M : NameAdmission} (history : PR 2) (p : PR 3) (i f x : Nat) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (A C : NamedTy) (ha : A.localType) (hc : C.localType)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length)
    (df : SourceWith M B (runtimeTruth history p) (codedRuntimeSymbols i) Γ f (.arr A C))
    (dx : SourceWith M B (runtimeTruth history p) (codedRuntimeSymbols i) Γ x A) :
    SourceWith M B (runtimeTruth history p) (codedRuntimeSymbols i) Γ (pack [3,f,x]) C :=
  SourceWith.fromLocal hc (fun names hnames U e=>by
    let s:=codedRuntimeSymbols i
    have hAC : (NamedTy.arr A C).localType := ⟨ha,hc⟩
    have h₁:=df.localComp hΓ hAC names hnames U e
    have h₂:=dx.localComp hΓ ha names hnames U e
    let P := comp s (arrow s (localPred s names U A) (localPred s names U C)) (.num f) e NTerm.var
    let Q := comp s (localPred s names U A) (.num x) e NTerm.var
    apply useSequent [P,Q] (appFundamentalCore history p i f x (localPred s names U A) (localPred s names U C) e NTerm.var hB hi)
    intro z hz
    by_cases he : z=P
    · subst z; exact h₁
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      have h:=hz.resolve_left he; subst z; exact h₂)
end


section
open ParameterFreeReaders Aperture.Bridge Aperture.KB
open PRSource (graphAtom graphRename graphBody)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND
variable {B : Bank}
def SourceWith.gen {M : NameAdmission} (history : PR 2) (p : PR 3) (i t : Nat) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (C : NamedTy) (hc : C.general)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length)
    (sub : SourceWith M B (runtimeTruth history p) (codedRuntimeSymbols i) (Γ.map (NamedTy.rename Nat.succ)) t C) :
    SourceWith M B (runtimeTruth history p) (codedRuntimeSymbols i) Γ (pack [4,t]) (.all C) := by
  intro names hnames ρ e k W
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
    · apply weaken _ (genBadElimWith history p i t Γ hΓ C hc sub N (M.shift hnames) R e' (.var 0)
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
end


section
open ParameterFreeReaders Aperture.Bridge Aperture.KB Numeric
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp weaken)
variable {B : Bank}
theorem namedSource (history : PR 2) (p : PR 3) (i : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length)
    {D Γ : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (names : Nat→Formula) (hNames : ClosedNames names)
    (aliasProof : ∀ n C, D[n]?=some C → AliasWitnessProof B (runtimeTruth history p) (codedRuntimeSymbols i) names n C)
    (h : PositiveTyped D Γ t A) (hΓ : ∀ a∈Γ,a.localType) :
    Nonempty (SourceWith (fixedNames names hNames) B (runtimeTruth history p) (codedRuntimeSymbols i) Γ (termCode t) A) := by
  let S := codedRuntimeSymbols i
  induction h with
  | @var Γ j A hj hv=>
    have ha:=hΓ A (List.mem_of_getElem? hj)
    exact ⟨SourceWith.fromLocal ha (fun names hnames ρ e=>by
      apply weaken _ (variableFundamentalCore history p i j (localPred S names ρ A) e NTerm.var hB hi)
      intro g hg
      have eq:=List.mem_singleton.mp hg; subst g
      exact envRosterMember j _ _ _ _ (by simp [List.getElem?_map,hj,S]))⟩
  | @num Γ n=>
    exact ⟨SourceWith.fromLocal (show NamedTy.nat.localType from True.intro) (fun _ _ _ e=>
      weaken (by intro g hg; exact False.elim (List.not_mem_nil hg))
        (numeralFundamental history p i n e NTerm.var hB hi))⟩
  | draw=>
    exact ⟨SourceWith.fromLocal (show NamedTy.nat.localType from True.intro) (fun _ _ _ e=>
      weaken (by intro g hg; exact False.elim (List.not_mem_nil hg))
        (drawCompFundamental history p i e NTerm.var hB hi))⟩
  | @lam Γ A C t ha hv ht ih=>
    have hΓ' : ∀ a∈A::Γ,a.localType := by intro a h; rcases List.mem_cons.mp h with rfl|h; exact ha; exact hΓ a h
    obtain ⟨d⟩:=ih hΓ'
    have hc:=namedGeneral bank ht
    cases he : localBool C with
    | true=>exact ⟨SourceWith.localLam history p i (termCode t) Γ hΓ A C ha ((localBoolExact _).mp he) hB hi d⟩
    | false=>
      have hn : ¬(NamedTy.arr A C).localType := fun h=>by have hh:localBool C=true:=(localBoolExact _).mpr h.2; rw [hh] at he; contradiction
      exact ⟨SourceWith.lamNonlocal history p i (termCode t) Γ hΓ A C ha hc hn hB hi d⟩
  | @app Γ A C f x hf hx ihf ihx=>
    obtain ⟨df⟩:=ihf hΓ
    obtain ⟨dx⟩:=ihx hΓ
    have hAC:=namedGeneral bank hf
    have ha:=hAC.1
    have hc:=hAC.2
    cases he : localBool C with
    | true=>exact ⟨SourceWith.localApp history p i (termCode f) (termCode x) Γ hΓ A C ha ((localBoolExact _).mp he) hB hi df dx⟩
    | false=>
      have hn : ¬(NamedTy.arr A C).localType := fun h=>by have hh:localBool C=true:=(localBoolExact _).mpr h.2; rw [hh] at he; contradiction
      exact ⟨SourceWith.appNonlocal history p i (termCode f) (termCode x) Γ hΓ A C ha hc hn hB hi df dx⟩
  | @gen Γ C t ht ih=>
    have hΓ' : ∀ a∈Γ.map (NamedTy.rename Nat.succ),a.localType := by
      intro a h; obtain ⟨b,hb,rfl⟩:=List.mem_map.mp h
      exact (localRenameIff _ _).mpr (hΓ b hb)
    obtain ⟨d⟩:=ih hΓ'
    exact ⟨SourceWith.gen history p i (termCode t) Γ hΓ C (namedGeneral bank ht) hB hi d⟩
  | @spec Γ D C t hd hv hv' ht ih=>
    obtain ⟨d⟩:=ih hΓ
    exact ⟨SourceWith.spec history p i (termCode t) Γ hΓ C D (show C.general from namedGeneral bank (A:=.all C) ht) hd hB hi d⟩
  | @prim Γ c t u ht hu iht ihu=>
    obtain ⟨dt⟩:=iht hΓ
    obtain ⟨du⟩:=ihu hΓ
    have hn : NamedTy.nat.localType := True.intro
    exact ⟨SourceWith.fromLocal hn (fun names hnames ρ e=>by
      have h₁:=dt.localComp hΓ hn names hnames ρ e
      have h₂:=du.localComp hΓ hn names hnames ρ e
      let P := comp S (numeralPred S) (.num (termCode t)) e NTerm.var
      let Q := comp S (numeralPred S) (.num (termCode u)) e NTerm.var
      apply useSequent [P,Q] (primFundamentalCore history p i c (termCode t) (termCode u) e NTerm.var hB hi)
      intro a ha
      by_cases he : a=P
      · subst a; exact h₁
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        have e:=ha.resolve_left he; subst a; exact h₂)⟩
  | @recur Γ A n z st ha hv hn hz hs ihn ihz ihs=>
    obtain ⟨dn⟩:=ihn hΓ
    obtain ⟨dz⟩:=ihz hΓ
    obtain ⟨ds⟩:=ihs hΓ
    have hNat : NamedTy.nat.localType := True.intro
    have hStep : (NamedTy.arr .nat (.arr A A)).localType := ⟨hNat,ha,ha⟩
    exact ⟨SourceWith.fromLocal ha (fun names hnames ρ e=>by
      have h₁:=dn.localComp hΓ hNat names hnames ρ e
      have h₂:=dz.localComp hΓ ha names hnames ρ e
      have h₃:=ds.localComp hΓ hStep names hnames ρ e
      let P := comp S (numeralPred S) (.num (termCode n)) e NTerm.var
      let Q := comp S (localPred S names ρ A) (.num (termCode z)) e NTerm.var
      let R := comp S (stepCandidate S (localPred S names ρ A)) (.num (termCode st)) e NTerm.var
      apply useSequent [P,Q,R] (recFundamentalCore history p i (termCode n) (termCode z) (termCode st) (localPred S names ρ A) e NTerm.var hB hi)
      intro a ha'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha'
      by_cases he : a=P
      · subst a; exact h₁
      · have h:=ha'.resolve_left he
        by_cases he' : a=Q
        · subst a; exact h₂
        · have e:=h.resolve_left he'; subst a; exact h₃)⟩
  | @fold Γ t n A ha ht ih=>
    obtain ⟨d⟩:=ih hΓ
    exact ⟨(d.fixed.foldAlias (aliasProof n A ha)).admissible hNames⟩
  | @unfold Γ t n A ha ht ih=>
    obtain ⟨d⟩:=ih hΓ
    exact ⟨(d.fixed.unfoldAlias (acyclicGeneral bank A (List.mem_of_getElem? ha)) (aliasProof n A ha)).admissible hNames⟩
end


section
open Aperture.Bridge Aperture.KB ParameterFreeReaders Numeric
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp theoremIn allElim impElim orRight)
open _root_.ParameterFreeReaders.Buchholz.ID.ND (historyTopFromConfig)
variable {B : Bank}
def terminalWitnessed (history : PR 2) (p : PR 3) (i : Nat) (A : NamedTy)
    (names ρ : Nat→Formula) (W : WitnessData)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p) []
      (structuredGood (codedRuntimeSymbols i) A names ρ (.num (pack [0])) W) :=
  structuredGoodIntro _ _ _ _ _ _ [] (orRight (theoremIn (terminalDone history p i hB hi (.var 0))))


def FixedWitnessedSource.config (history : PR 2) (p : PR 3) (i : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length)
    {t : ParameterFreeReaders.Term} {A : NamedTy}
    (names ρ : Nat→Formula)
    (d : FixedWitnessedSource B (runtimeTruth history p) (codedRuntimeSymbols i) names [] (termCode t) A) :
    StandardProof B (runtimeTruth history p) [.row i (.num (configCode (.eval t [] .done))) true] := by
  let s:=codedRuntimeSymbols i
  let G:=structuredGood s A names ρ (.num (pack [0])) .dummy
  have h:=d ρ (.num 0) (.num (pack [0])) .dummy
  have g:=terminalWitnessed history p i A names ρ .dummy hB hi
  have hE : Derives B (runtimeTruth history p) [] (evalOK s (.num (termCode t)) (.num 0) (.num (pack [0]))) := by
    apply useSequent [G] h
    intro a ha; have he:=List.mem_singleton.mp ha; subst a; exact g
  let c := configCode (.eval t [] .done)
  have e : c=pack [0,termCode t,0,pack [0]] := by simp only [c,configCode,envCode_nil,stackCode]
  change Derives B (runtimeTruth history p) [] (graphOK i 11 [.num (termCode t),.num 0,.num (pack [0])]) at hE
  have hA:=allElim (.num c) hE
  change Derives B (runtimeTruth history p) [] (_root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND.imp
    (.arith 11 [.num (termCode t),.num 0,.num (pack [0]),.num c] true) (.row i (.num c) true)) at hA
  have hG : Derives B (runtimeTruth history p) [] (.arith 11 [.num (termCode t),.num 0,.num (pack [0]),.num c] true) := by
    apply theoremIn
    apply StandardProof.arithmetic
    intro env
    change runtimeTruth history p 11 [termCode t,0,pack [0],c]=true
    exact (truthEval _ _ _ _ _ _).mpr e
  exact impElim hA hG
noncomputable def namedConfig (history : PR 2) (p : PR 3) (i : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length)
    {D : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (names : Nat→Formula) (hNames : ClosedNames names)
    (aliasProof : ∀ n C, D[n]?=some C → AliasWitnessProof B (runtimeTruth history p) (codedRuntimeSymbols i) names n C)
    (h : PositiveTyped D [] t A) (ρ : Nat→Formula) :
    StandardProof B (runtimeTruth history p) [.row i (.num (configCode (.eval t [] .done))) true] :=
  FixedWitnessedSource.config history p i hB hi names ρ (Classical.choice (namedSource history p i hB hi bank names hNames aliasProof h (by simp))).fixed
end

end ParameterFreeReaders.Buchholz.ID.Candidates.Closure
