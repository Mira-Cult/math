import ParameterFreeReadersCoding.AdmissibleLambda
import ParameterFreeReadersCoding.WitnessedLocalRules
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB Numeric
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp weaken)
variable {B : Bank}

def SourceWith.localCompParams {M : NameAdmission} {truth : Nat→List Nat→Bool} {s : RuntimeSymbols}
    {Γ : List NamedTy} (hΓ : ∀ a∈Γ,a.localType) {t : Nat} {a : NamedTy} (ha : a.localType)
    (d : SourceWith M B truth s Γ t a) (names : Nat→Formula) (hnames : M.holds names) (U : Nat→Formula) (e : NTerm) (ρ : Nat→NTerm) :
    Derives B truth (envRoster (Γ.map (localPred s names U)) e ρ)
      (comp s (localPred s names U a) (.num t) e ρ) := by
  rw [envRoster,envRosterFromParam _ _ hΓ,compParam,localPred_param _ _ _ _ ha]
  exact d.localComp hΓ ha _ (M.param names hnames ρ) _ e

def SourceWith.localLam {M : NameAdmission} (history : PR 2) (p : PR 3) (i t : Nat) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (A C : NamedTy) (ha : A.localType) (hc : C.localType)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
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
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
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

#print axioms SourceWith.localCompParams
#print axioms SourceWith.localLam
#print axioms SourceWith.localApp
end ParameterFreeReaders.Buchholz.ID.Candidates
