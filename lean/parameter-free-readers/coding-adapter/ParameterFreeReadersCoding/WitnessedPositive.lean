import ParameterFreeReadersCoding.WitnessedLocalRules
import ParameterFreeReadersCoding.WitnessedGen
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB Numeric
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp weaken)
variable {B : Bank}

theorem aliasFreeGeneral {Γ : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (h : PositiveTyped [] Γ t A) : A.general := by
  induction h with
  | var _ hv=>exact hv.1
  | num | draw | prim=>trivial
  | lam ha _ _ ih=>exact ⟨ha,ih⟩
  | app _ _ ih _=>exact ih.2
  | gen _ ih=>exact ih
  | spec _ _ hv _ _=>exact hv.1
  | recur _ hv _ _ _ _ _ _=>exact hv.1
  | fold h _ _ | unfold h _ _=>simp at h

/-- Every alias-free accepted positive typing has a finite actual
ordinary ID source proof schema, constructed by induction on its
given typing derivation. No proof predicate or code search is invoked.
The original acceptance judgment lives in Prop, so its finite proof
data are returned under Nonempty; the individual rule constructors
are literal Type-valued proof functions. -/
theorem aliasFreeSource (history : PR 2) (p : PR 3) (i : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    {Γ : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (h : PositiveTyped [] Γ t A) (hΓ : ∀ a∈Γ,a.localType) :
    Nonempty (WitnessedSource B (runtimeTruth history p) (codedRuntimeSymbols i) Γ (termCode t) A) := by
  let S := codedRuntimeSymbols i
  induction h with
  | @var Γ j A hj hv=>
    have ha:=hΓ A (List.mem_of_getElem? hj)
    exact ⟨WitnessedSource.fromLocal ha (fun names ρ e=>by
      apply weaken _ (variableFundamentalCore history p i j (localPred S names ρ A) e NTerm.var hB hi)
      intro g hg
      have eq:=List.mem_singleton.mp hg; subst g
      exact envRosterMember j _ _ _ _ (by simp [List.getElem?_map,hj,S]))⟩
  | @num Γ n=>
    exact ⟨WitnessedSource.fromLocal (show NamedTy.nat.localType from True.intro) (fun _ _ e=>
      weaken (by intro g hg; exact False.elim (List.not_mem_nil hg))
        (numeralFundamental history p i n e NTerm.var hB hi))⟩
  | draw=>
    exact ⟨WitnessedSource.fromLocal (show NamedTy.nat.localType from True.intro) (fun _ _ e=>
      weaken (by intro g hg; exact False.elim (List.not_mem_nil hg))
        (drawCompFundamental history p i e NTerm.var hB hi))⟩
  | @lam Γ A C t ha hv ht ih=>
    have hΓ' : ∀ a∈A::Γ,a.localType := by intro a h; rcases List.mem_cons.mp h with rfl|h; exact ha; exact hΓ a h
    obtain ⟨d⟩:=ih hΓ'
    have hc:=aliasFreeGeneral ht
    cases he : localBool C with
    | true=>exact ⟨WitnessedSource.localLam history p i (termCode t) Γ hΓ A C ha ((localBoolExact _).mp he) hB hi d⟩
    | false=>
      have hn : ¬(NamedTy.arr A C).localType := fun h=>by have hh:localBool C=true:=(localBoolExact _).mpr h.2; rw [hh] at he; contradiction
      exact ⟨WitnessedSource.lamNonlocal history p i (termCode t) Γ hΓ A C ha hc hn hB hi d⟩
  | @app Γ A C f x hf hx ihf ihx=>
    obtain ⟨df⟩:=ihf hΓ
    obtain ⟨dx⟩:=ihx hΓ
    have hAC:=aliasFreeGeneral hf
    have ha:=hAC.1
    have hc:=hAC.2
    cases he : localBool C with
    | true=>exact ⟨WitnessedSource.localApp history p i (termCode f) (termCode x) Γ hΓ A C ha ((localBoolExact _).mp he) hB hi df dx⟩
    | false=>
      have hn : ¬(NamedTy.arr A C).localType := fun h=>by have hh:localBool C=true:=(localBoolExact _).mpr h.2; rw [hh] at he; contradiction
      exact ⟨WitnessedSource.appNonlocal history p i (termCode f) (termCode x) Γ hΓ A C ha hc hn hB hi df dx⟩
  | @gen Γ C t ht ih=>
    have hΓ' : ∀ a∈Γ.map (NamedTy.rename Nat.succ),a.localType := by
      intro a h; obtain ⟨b,hb,rfl⟩:=List.mem_map.mp h
      exact (localRenameIff _ _).mpr (hΓ b hb)
    obtain ⟨d⟩:=ih hΓ'
    exact ⟨WitnessedSource.gen history p i (termCode t) Γ hΓ C (aliasFreeGeneral ht) hB hi d⟩
  | @spec Γ D C t hd hv hv' ht ih=>
    obtain ⟨d⟩:=ih hΓ
    exact ⟨WitnessedSource.spec history p i (termCode t) Γ hΓ C D (show C.general from aliasFreeGeneral (A:=.all C) ht) hd hB hi d⟩
  | @prim Γ c t u ht hu iht ihu=>
    obtain ⟨dt⟩:=iht hΓ
    obtain ⟨du⟩:=ihu hΓ
    have hn : NamedTy.nat.localType := True.intro
    exact ⟨WitnessedSource.fromLocal hn (fun names ρ e=>by
      have h₁:=dt.localComp hΓ hn names ρ e
      have h₂:=du.localComp hΓ hn names ρ e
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
    exact ⟨WitnessedSource.fromLocal ha (fun names ρ e=>by
      have h₁:=dn.localComp hΓ hNat names ρ e
      have h₂:=dz.localComp hΓ ha names ρ e
      have h₃:=ds.localComp hΓ hStep names ρ e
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
  | fold h _ _ | unfold h _ _=>simp at h

#print axioms aliasFreeSource
end ParameterFreeReaders.Buchholz.ID.Candidates
