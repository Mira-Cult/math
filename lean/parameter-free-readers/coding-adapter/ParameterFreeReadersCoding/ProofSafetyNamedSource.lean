import ParameterFreeReadersCoding.ProofSafetyAlias
import ParameterFreeReadersCoding.SimpleCompressed
import ParameterFreeReadersCoding.ProofSafetyGeneration
import ParameterFreeReadersCoding.ProofSafetyNonlocalLambda
import ParameterFreeReadersCoding.ProofSafetyNonlocalApplication
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000
set_option maxRecDepth 512
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB Numeric
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp weaken)
variable {B : Bank}

def SourceWith.allowed {M : NameAdmission} {truth : Nat→List Nat→Bool} {s : RuntimeSymbols}
    {Γ : List NamedTy} {t : Nat} {a : NamedTy}
    (d : SourceWith M B truth s Γ t a) (allow : Nat→Bool) : Prop :=
  ∀ names hn ρ e k W,(d names hn ρ e k W).leastAllowed allow=true

theorem namedSourceSafe (history : PR 2) (p : PR 3) (i : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    {D Γ : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (names : Nat→Formula) (hNames : ClosedNames names)
    (aliasProof : ∀ n C, D[n]?=some C → AliasWitnessProof B (runtimeTruth history p) (codedRuntimeSymbols i) names n C)
    (allow : Nat→Bool) (hAlias : ∀ n C h,(aliasProof n C h).allowed allow)
    (h : PositiveTyped D Γ t A) (hΓ : ∀ a∈Γ,a.localType) :
    Nonempty { d : SourceWith (fixedNames names hNames) B (runtimeTruth history p) (codedRuntimeSymbols i) Γ (termCode t) A //
      d.allowed allow } := by
  let S := codedRuntimeSymbols i
  induction h with
  | @var Γ j A hj hv=>
    have ha:=hΓ A (List.mem_of_getElem? hj)
    let d : ∀ (N : Nat→Formula) (_hn : (fixedNames names hNames).holds N) (ρ : Nat→Formula) (e : NTerm),
      Derives B (runtimeTruth history p) (envRoster (Γ.map (localPred S N ρ)) e NTerm.var) (comp S (localPred S N ρ A) (.num (termCode (.var j))) e NTerm.var) := fun N (_hn : (fixedNames names hNames).holds N) (ρ : Nat→Formula) (e : NTerm)=>by
      exact weaken (by intro g hg; have eq:=List.mem_singleton.mp hg; subst g
                       exact envRosterMember j _ _ _ _ (by simp [List.getElem?_map,hj,S]))
        (variableFundamentalCore history p i j (localPred S N ρ A) e NTerm.var hB hi)
    refine ⟨⟨SourceWith.fromLocal ha d,?_⟩⟩
    intro N hN R ev kk WW
    apply SourceWith.fromLocal_safe
    intro N hn ρ e
    apply ND.weaken_safe
    apply variableFundamentalCore_safe
  | @num Γ n=>
    refine ⟨⟨SourceWith.fromLocal (show NamedTy.nat.localType from True.intro) (fun _ _ _ e=>
      weaken (by intro g hg; exact False.elim (List.not_mem_nil hg)) (numeralFundamental history p i n e NTerm.var hB hi)),?_⟩⟩
    intro N hN R ev kk WW
    apply SourceWith.fromLocal_safe
    intro N hn ρ e
    apply ND.weaken_safe
    apply numeralFundamental_safe
  | draw=>
    refine ⟨⟨SourceWith.fromLocal (show NamedTy.nat.localType from True.intro) (fun _ _ _ e=>
      weaken (by intro g hg; exact False.elim (List.not_mem_nil hg)) (drawCompFundamental history p i e NTerm.var hB hi)),?_⟩⟩
    intro N hN R ev kk WW
    apply SourceWith.fromLocal_safe
    intro N hn ρ e
    apply ND.weaken_safe
    apply drawCompFundamental_safe
  | @lam Γ A C t ha hv ht ih=>
    have hΓ' : ∀ a∈A::Γ,a.localType := by intro a h; rcases List.mem_cons.mp h with rfl|h; exact ha; exact hΓ a h
    obtain ⟨⟨d,hd⟩⟩:=ih hΓ'
    have hc:=namedGeneral bank ht
    cases he : localBool C with
    | true=>
      refine ⟨⟨SourceWith.localLam history p i (termCode t) Γ hΓ A C ha ((localBoolExact _).mp he) hB hi d,?_⟩⟩
      intro N hN R ev kk WW
      apply SourceWith.localLam_safe
      exact hd
    | false=>
      have hn : ¬(NamedTy.arr A C).localType := fun h=>by have hh:localBool C=true:=(localBoolExact _).mpr h.2; rw [hh] at he; contradiction
      refine ⟨⟨SourceWith.lamNonlocal history p i (termCode t) Γ hΓ A C ha hc hn hB hi d,?_⟩⟩
      apply SourceWith.lamNonlocal_safe
      exact hd
  | @app Γ A C f x hf hx ihf ihx=>
    obtain ⟨⟨df,hdf⟩⟩:=ihf hΓ
    obtain ⟨⟨dx,hdx⟩⟩:=ihx hΓ
    have hAC:=namedGeneral bank hf
    have ha:=hAC.1
    have hc:=hAC.2
    cases he : localBool C with
    | true=>
      refine ⟨⟨SourceWith.localApp history p i (termCode f) (termCode x) Γ hΓ A C ha ((localBoolExact _).mp he) hB hi df dx,?_⟩⟩
      intro N hN R ev kk WW
      apply SourceWith.localApp_safe <;> assumption
    | false=>
      have hn : ¬(NamedTy.arr A C).localType := fun h=>by have hh:localBool C=true:=(localBoolExact _).mpr h.2; rw [hh] at he; contradiction
      refine ⟨⟨SourceWith.appNonlocal history p i (termCode f) (termCode x) Γ hΓ A C ha hc hn hB hi df dx,?_⟩⟩
      apply SourceWith.appNonlocal_safe <;> assumption
  | @gen Γ C t ht ih=>
    have hΓ' : ∀ a∈Γ.map (NamedTy.rename Nat.succ),a.localType := by
      intro a h; obtain ⟨b,hb,rfl⟩:=List.mem_map.mp h
      exact (localRenameIff _ _).mpr (hΓ b hb)
    obtain ⟨⟨d,hd⟩⟩:=ih hΓ'
    refine ⟨⟨SourceWith.gen history p i (termCode t) Γ hΓ C (namedGeneral bank ht) hB hi d,?_⟩⟩
    apply SourceWith.gen_safe; exact hd
  | @spec Γ D C t hd hv hv' ht ih=>
    obtain ⟨⟨d,hs⟩⟩:=ih hΓ
    refine ⟨⟨SourceWith.spec history p i (termCode t) Γ hΓ C D (show C.general from namedGeneral bank (A:=.all C) ht) hd hB hi d,?_⟩⟩
    apply SourceWith.spec_safe; exact hs
  | @prim Γ c t u ht hu iht ihu=>
    obtain ⟨⟨dt,hdt⟩⟩:=iht hΓ
    obtain ⟨⟨du,hdu⟩⟩:=ihu hΓ
    have hn : NamedTy.nat.localType := True.intro
    let d : ∀ (N : Nat→Formula) (_hn : (fixedNames names hNames).holds N) (ρ : Nat→Formula) (e : NTerm),
      Derives B (runtimeTruth history p) (envRoster (Γ.map (localPred S N ρ)) e NTerm.var) (comp S (localPred S N ρ NamedTy.nat) (.num (termCode (.prim c t u))) e NTerm.var) := fun N (_hn : (fixedNames names hNames).holds N) (ρ : Nat→Formula) (e : NTerm)=>by
      have h₁:=dt.localComp hΓ hn N _hn ρ e
      have h₂:=du.localComp hΓ hn N _hn ρ e
      let P := comp S (numeralPred S) (.num (termCode t)) e NTerm.var
      let Q := comp S (numeralPred S) (.num (termCode u)) e NTerm.var
      exact useSequent [P,Q] (primFundamentalCore history p i c (termCode t) (termCode u) e NTerm.var hB hi)
        (fun a ha=>by
          by_cases he : a=P
          · subst a; exact h₁
          · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
            have h:=ha.resolve_left he; subst a; exact h₂)
    refine ⟨⟨SourceWith.fromLocal hn d,?_⟩⟩
    intro N hN R ev kk WW
    apply SourceWith.fromLocal_safe
    intro N hN ρ e
    simp only [d]
    apply useSequent_safe
    · apply primFundamentalCore_safe
    · intro a ha
      split
      · subst a; exact SourceWith.localComp_safe _ _ _ _ _ _ _ _ hdt
      · singleton_roster_eq; exact SourceWith.localComp_safe _ _ _ _ _ _ _ _ hdu
  | @recur Γ A n z st ha hv hn hz hs ihn ihz ihs=>
    obtain ⟨⟨dn,hdn⟩⟩:=ihn hΓ
    obtain ⟨⟨dz,hdz⟩⟩:=ihz hΓ
    obtain ⟨⟨ds,hds⟩⟩:=ihs hΓ
    have hNat : NamedTy.nat.localType := True.intro
    have hStep : (NamedTy.arr .nat (.arr A A)).localType := ⟨hNat,ha,ha⟩
    let d : ∀ (N : Nat→Formula) (_hn : (fixedNames names hNames).holds N) (ρ : Nat→Formula) (e : NTerm),
      Derives B (runtimeTruth history p) (envRoster (Γ.map (localPred S N ρ)) e NTerm.var) (comp S (localPred S N ρ A) (.num (termCode (.recur n z st))) e NTerm.var) := fun N (_hn : (fixedNames names hNames).holds N) (ρ : Nat→Formula) (e : NTerm)=>by
      have h₁:=dn.localComp hΓ hNat N _hn ρ e
      have h₂:=dz.localComp hΓ ha N _hn ρ e
      have h₃:=ds.localComp hΓ hStep N _hn ρ e
      let P := comp S (numeralPred S) (.num (termCode n)) e NTerm.var
      let Q := comp S (localPred S N ρ A) (.num (termCode z)) e NTerm.var
      let R := comp S (stepCandidate S (localPred S N ρ A)) (.num (termCode st)) e NTerm.var
      exact useSequent [P,Q,R] (recFundamentalCore history p i (termCode n) (termCode z) (termCode st) (localPred S N ρ A) e NTerm.var hB hi)
        (fun a ha'=>by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at ha'
          by_cases he : a=P
          · subst a; exact h₁
          · have h:=ha'.resolve_left he
            by_cases he' : a=Q
            · subst a; exact h₂
            · have e:=h.resolve_left he'; subst a; exact h₃)
    refine ⟨⟨SourceWith.fromLocal ha d,?_⟩⟩
    intro N hN R ev kk WW
    apply SourceWith.fromLocal_safe
    intro N hN ρ e
    simp only [d]
    apply useSequent_safe
    · apply recFundamentalCore_safe
    · intro a ha'
      split
      · subst a; exact SourceWith.localComp_safe _ _ _ _ _ _ _ _ hdn
      · split
        · subst a; exact SourceWith.localComp_safe _ _ _ _ _ _ _ _ hdz
        · singleton_roster_eq; exact SourceWith.localComp_safe _ _ _ _ _ _ _ _ hds
  | @fold Γ t n A ha ht ih=>
    obtain ⟨⟨d,hd⟩⟩:=ih hΓ
    refine ⟨⟨(d.fixed.foldAlias (aliasProof n A ha)).admissible hNames,?_⟩⟩
    intro N hN R ev kk WW
    apply FixedWitnessedSource.admissible_safe
    apply FixedWitnessedSource.foldAlias_safe
    · exact hAlias n A ha
    · intro ρ e k W; apply SourceWith.fixed_safe; exact hd
  | @unfold Γ t n A ha ht ih=>
    obtain ⟨⟨d,hd⟩⟩:=ih hΓ
    refine ⟨⟨(d.fixed.unfoldAlias (acyclicGeneral bank A (List.mem_of_getElem? ha)) (aliasProof n A ha)).admissible hNames,?_⟩⟩
    intro N hN R ev kk WW
    apply FixedWitnessedSource.admissible_safe
    apply FixedWitnessedSource.unfoldAlias_safe
    · exact hAlias n A ha
    · intro ρ e k W; apply SourceWith.fixed_safe; exact hd

#print axioms namedSourceSafe
end ParameterFreeReaders.Buchholz.ID.Candidates
