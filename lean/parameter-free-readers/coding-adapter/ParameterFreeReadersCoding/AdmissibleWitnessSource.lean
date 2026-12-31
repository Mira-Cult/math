import ParameterFreeReadersCoding.WitnessedAliasRules
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp weaken)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- Name interpretations can be restricted to a family closed under
capture-safe numeric parameter substitutions. This is the precise
stability needed to reuse the fixed-derivation rule compiler. -/
structure NameAdmission where
  holds : (Nat→Formula)→Prop
  param : ∀ names,holds names → ∀ σ,holds (fun i=>paramSubst (names i) σ)

theorem NameAdmission.shift (M : NameAdmission) {names : Nat→Formula} (h : M.holds names) :
    M.holds (shiftPred ∘ names) := M.param names h _

def anyNames : NameAdmission := ⟨fun _=>True,fun _ _ _=>True.intro⟩

def ClosedNames (names : Nat→Formula) : Prop := ∀ i n, n∈(names i).free → n=0

theorem namesParamEq (names : Nat→Formula) (h : ClosedNames names) (σ : Nat→NTerm) :
    (fun i=>paramSubst (names i) σ)=names := by
  funext i
  unfold paramSubst
  calc
    _=(names i).subst NTerm.var := by
      apply Formula.subst_congr
      intro n hn
      have he:=h i n hn; subst n; rfl
    _=_:=Formula.subst_var _

def fixedNames (names : Nat→Formula) (h : ClosedNames names) : NameAdmission where
  holds := fun N=>N=names
  param := fun N he σ=>by subst N; exact namesParamEq names h σ

def SourceWith (M : NameAdmission) (B : Bank) (truth : Nat→List Nat→Bool) (s : RuntimeSymbols)
    (Γ : List NamedTy) (t : Nat) (a : NamedTy) : Type :=
  ∀ (names : Nat→Formula), M.holds names → ∀ (ρ : Nat→Formula) (e k : NTerm) (W : WitnessData),
    Derives B truth (structuredGood s a names ρ k W::envRoster (Γ.map (localPred s names ρ)) e NTerm.var)
      (evalOK s (.num t) e k)

def WitnessedSource.generalize {s Γ t a} (d : WitnessedSource B truth s Γ t a) (M : NameAdmission) :
    SourceWith M B truth s Γ t a := fun names _ ρ e k W=>d names ρ e k W

def SourceWith.unrestricted {s Γ t a} (d : SourceWith anyNames B truth s Γ t a) :
    WitnessedSource B truth s Γ t a := fun names ρ e k W=>d names True.intro ρ e k W

def SourceWith.fixed {s Γ t a} {names : Nat→Formula} {hc : ClosedNames names}
    (d : SourceWith (fixedNames names hc) B truth s Γ t a) : FixedWitnessedSource B truth s names Γ t a :=
  fun ρ e k W=>d names rfl ρ e k W

def FixedWitnessedSource.admissible {s Γ t a} {names : Nat→Formula} (hc : ClosedNames names)
    (d : FixedWitnessedSource B truth s names Γ t a) : SourceWith (fixedNames names hc) B truth s Γ t a := by
  intro N h ρ e k W
  change N=names at h
  subst N; exact d ρ e k W

def SourceWith.localComp {M : NameAdmission} {s : RuntimeSymbols}
    {Γ : List NamedTy} (hΓ : ∀ a∈Γ,a.localType) {t : Nat} {a : NamedTy} (ha : a.localType)
    (d : SourceWith M B truth s Γ t a) (names : Nat→Formula) (hn : M.holds names) (ρ : Nat→Formula) (e : NTerm) :
    Derives B truth (envRoster (Γ.map (localPred s names ρ)) e NTerm.var)
      (comp s (localPred s names ρ a) (.num t) e NTerm.var) := by
  apply compIntro
  rw [envRosterShift _ _ hΓ]
  have h:=d (shiftPred ∘ names) (M.shift hn) (shiftPred ∘ ρ) (e.rename Nat.succ) (.var 0) .dummy
  rw [structuredGoodLocal _ _ ha,witnessedGoodLocal _ _ ha,←shiftLocal _ _ _ _ ha] at h
  unfold read at h
  unfold shiftPred at h
  rw [←good_param,inst_param] at h
  exact h

def SourceWith.fromLocal {M : NameAdmission} {s : RuntimeSymbols}
    {Γ : List NamedTy} {t : Nat} {a : NamedTy} (ha : a.localType)
    (d : ∀ names, M.holds names → ∀ ρ e, Derives B truth (envRoster (Γ.map (localPred s names ρ)) e NTerm.var)
      (comp s (localPred s names ρ a) (.num t) e NTerm.var)) : SourceWith M B truth s Γ t a := by
  intro names hn ρ e k W
  have hd : Derives B truth
    (structuredGood s a names ρ k W::envRoster (Γ.map (localPred s names ρ)) e NTerm.var)
    (comp s (localPred s names ρ a) (.num t) e NTerm.var) :=
      weaken (fun _ hm=>List.mem_cons_of_mem _ hm) (d names hn ρ e)
  have hg : Derives B truth
    (structuredGood s a names ρ k W::envRoster (Γ.map (localPred s names ρ)) e NTerm.var)
    (inst (good s (localPred s names ρ a)) k NTerm.var) := by
    rw [structuredGoodLocal _ _ ha,witnessedGoodLocal _ _ ha]
    exact hyp List.mem_cons_self
  exact compElim s _ _ _ _ _ _ hd hg

#print axioms namesParamEq
#print axioms SourceWith.localComp
#print axioms SourceWith.fromLocal
end ParameterFreeReaders.Buchholz.ID.Candidates
