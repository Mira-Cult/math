import ParameterFreeReadersCoding.WitnessedLambda
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB Numeric
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp weaken)
variable {B : Bank}

theorem compParam (s : RuntimeSymbols) (C : Formula) (t e : NTerm) (ρ : Nat→NTerm) :
    comp s C t e ρ=comp s (paramSubst C ρ) t e NTerm.var := by
  unfold comp
  rw [←good_param,inst_param]
  congr 4

theorem entryParam (j : Nat) (C : Formula) (e : NTerm) (ρ : Nat→NTerm) :
    entry j C e ρ=entry j (paramSubst C ρ) e NTerm.var := by
  unfold entry
  rw [inst_param]
  congr 4

theorem envRosterFromParam (s : RuntimeSymbols) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (j : Nat) (names U : Nat→Formula) (e : NTerm) (ρ : Nat→NTerm) :
    envRosterFrom j (Γ.map (localPred s names U)) e ρ=
      envRosterFrom j (Γ.map (localPred s (fun i=>paramSubst (names i) ρ) (fun i=>paramSubst (U i) ρ))) e NTerm.var := by
  induction Γ generalizing j with
  | nil=>rfl
  | cons a Γ ih=>
    simp only [List.map_cons,envRosterFrom]
    rw [entryParam,localPred_param _ _ _ _ (hΓ a List.mem_cons_self),ih (fun a ha=>hΓ a (List.mem_cons_of_mem _ ha))]

def WitnessedSource.localCompParams {truth : Nat→List Nat→Bool} {s : RuntimeSymbols}
    {Γ : List NamedTy} (hΓ : ∀ a∈Γ,a.localType) {t : Nat} {a : NamedTy} (ha : a.localType)
    (d : WitnessedSource B truth s Γ t a) (names U : Nat→Formula) (e : NTerm) (ρ : Nat→NTerm) :
    Derives B truth (envRoster (Γ.map (localPred s names U)) e ρ)
      (comp s (localPred s names U a) (.num t) e ρ) := by
  rw [envRoster,envRosterFromParam _ _ hΓ,compParam,localPred_param _ _ _ _ ha]
  exact d.localComp hΓ ha _ _ e

def WitnessedSource.localLam (history : PR 2) (p : PR 3) (i t : Nat) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (A C : NamedTy) (ha : A.localType) (hc : C.localType)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    (sub : WitnessedSource B (runtimeTruth history p) (codedRuntimeSymbols i) (A::Γ) t C) :
    WitnessedSource B (runtimeTruth history p) (codedRuntimeSymbols i) Γ (pack [2,t]) (.arr A C) :=
  WitnessedSource.fromLocal ⟨ha,hc⟩ (fun names U e=>by
    let s:=codedRuntimeSymbols i
    let hΓ' : ∀ a∈A::Γ,a.localType := by
      intro a h; rcases List.mem_cons.mp h with rfl|h; exact ha; exact hΓ a h
    have hBody:=bodyHypFrom history p i t (localPred s names U A) (localPred s names U C) (Γ.map (localPred s names U)) e NTerm.var
      (fun e' ρ'=>sub.localCompParams hΓ' hc names U e' ρ')
    apply useSequent _ (lambdaFundamentalCore history p i t (localPred s names U A) (localPred s names U C) e NTerm.var hB hi)
    intro a h; have he:=List.mem_singleton.mp h; subst a; exact hBody)

def WitnessedSource.localApp (history : PR 2) (p : PR 3) (i f x : Nat) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (A C : NamedTy) (ha : A.localType) (hc : C.localType)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    (df : WitnessedSource B (runtimeTruth history p) (codedRuntimeSymbols i) Γ f (.arr A C))
    (dx : WitnessedSource B (runtimeTruth history p) (codedRuntimeSymbols i) Γ x A) :
    WitnessedSource B (runtimeTruth history p) (codedRuntimeSymbols i) Γ (pack [3,f,x]) C :=
  WitnessedSource.fromLocal hc (fun names U e=>by
    let s:=codedRuntimeSymbols i
    have hAC : (NamedTy.arr A C).localType := ⟨ha,hc⟩
    have h₁:=df.localComp hΓ hAC names U e
    have h₂:=dx.localComp hΓ ha names U e
    let P := comp s (arrow s (localPred s names U A) (localPred s names U C)) (.num f) e NTerm.var
    let Q := comp s (localPred s names U A) (.num x) e NTerm.var
    apply useSequent [P,Q] (appFundamentalCore history p i f x (localPred s names U A) (localPred s names U C) e NTerm.var hB hi)
    intro z hz
    by_cases he : z=P
    · subst z; exact h₁
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      have h:=hz.resolve_left he; subst z; exact h₂)

#print axioms WitnessedSource.localCompParams
#print axioms WitnessedSource.localLam
#print axioms WitnessedSource.localApp
end ParameterFreeReaders.Buchholz.ID.Candidates
