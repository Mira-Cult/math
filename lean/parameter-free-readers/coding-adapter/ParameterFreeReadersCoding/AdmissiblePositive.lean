import ParameterFreeReadersCoding.AdmissibleLocalRules
import ParameterFreeReadersCoding.AdmissibleGen
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB Numeric
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp weaken)
variable {B : Bank}

theorem acyclicGeneral {D : List NamedTy} (h : Acyclic D) : ∀ A∈D,A.general := by
  induction h with
  | nil=>simp
  | snoc _ hg _ _ ih=>
    intro A ha
    rcases List.mem_append.mp ha with ha|ha
    · exact ih A ha
    · have e:=List.mem_singleton.mp ha; subst A; exact hg

theorem namedGeneral {D Γ : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (h : PositiveTyped D Γ t A) : A.general := by
  induction h with
  | var _ hv=>exact hv.1
  | num | draw | prim=>trivial
  | lam ha _ _ ih=>exact ⟨ha,ih⟩
  | app _ _ ih _=>exact ih.2
  | gen _ ih=>exact ih
  | spec _ _ hv _ _=>exact hv.1
  | recur _ hv _ _ _ _ _ _=>exact hv.1
  | fold _ _ _=>trivial
  | unfold h _ _=>exact acyclicGeneral bank _ (List.mem_of_getElem? h)

/-- Actual finite-ID proof schema for all accepted positive readers
relative to a finite bank of verified alias witness proofs.
No semantic candidate existence assumption is used. -/
theorem namedSource (history : PR 2) (p : PR 3) (i : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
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

#print axioms namedSource
end ParameterFreeReaders.Buchholz.ID.Candidates
