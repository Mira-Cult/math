import ParameterFreeReadersCoding.AppWitnessRule
import ParameterFreeReadersCoding.SimpleReaderSource
import ParameterFreeReadersCoding.PositiveWitnessLocal
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp weaken)
variable {B : Bank}

theorem entryShiftPred (j : Nat) (C : Formula) (e : NTerm) :
    entry j C e (shiftAssignment NTerm.var)=entry j (shiftPred C) e NTerm.var := by
  unfold entry shiftPred
  rw [inst_param]
  rfl

theorem envRosterFromShift (s : RuntimeSymbols) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (j : Nat) (names ρ : Nat→Formula) (e : NTerm) :
    envRosterFrom j (Γ.map (localPred s names ρ)) e (shiftAssignment NTerm.var)=
      envRosterFrom j (Γ.map (localPred s (shiftPred ∘ names) (shiftPred ∘ ρ))) e NTerm.var := by
  induction Γ generalizing j with
  | nil=>rfl
  | cons a Γ ih=>
    simp only [List.map_cons,envRosterFrom]
    rw [entryShiftPred,shiftLocal _ _ _ _ (hΓ a List.mem_cons_self),ih (fun a ha=>hΓ a (List.mem_cons_of_mem _ ha))]

theorem envRosterShift (s : RuntimeSymbols) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (names ρ : Nat→Formula) (e : NTerm) :
    (envRoster (Γ.map (localPred s names ρ)) e NTerm.var).map (Formula.rename Nat.succ)=
      envRoster (Γ.map (localPred s (shiftPred ∘ names) (shiftPred ∘ ρ))) (e.rename Nat.succ) NTerm.var := by
  rw [envRosterRename]
  exact envRosterFromShift s Γ hΓ 0 names ρ _

/-- Finite proof schema at a fixed source typing rule. Arbitrary
arithmetic candidate templates and witness fields are syntactic data;
the result is an actual finite derivation. -/
def WitnessedSource (B : Bank) (truth : Nat→List Nat→Bool) (s : RuntimeSymbols)
    (Γ : List NamedTy) (t : Nat) (a : NamedTy) : Type :=
  ∀ (names ρ : Nat→Formula) (e k : NTerm) (W : WitnessData),
    Derives B truth (structuredGood s a names ρ k W::envRoster (Γ.map (localPred s names ρ)) e NTerm.var)
      (evalOK s (.num t) e k)

def WitnessedSource.localComp {truth : Nat→List Nat→Bool} {s : RuntimeSymbols}
    {Γ : List NamedTy} (hΓ : ∀ a∈Γ,a.localType) {t : Nat} {a : NamedTy} (ha : a.localType)
    (d : WitnessedSource B truth s Γ t a) (names ρ : Nat→Formula) (e : NTerm) :
    Derives B truth (envRoster (Γ.map (localPred s names ρ)) e NTerm.var)
      (comp s (localPred s names ρ a) (.num t) e NTerm.var) := by
  apply compIntro
  rw [envRosterShift _ _ hΓ]
  have h:=d (shiftPred ∘ names) (shiftPred ∘ ρ) (e.rename Nat.succ) (.var 0) .dummy
  rw [structuredGoodLocal _ _ ha,witnessedGoodLocal _ _ ha,←shiftLocal _ _ _ _ ha] at h
  unfold read at h
  unfold shiftPred at h
  rw [←good_param,inst_param] at h
  exact h

def WitnessedSource.fromLocal {truth : Nat→List Nat→Bool} {s : RuntimeSymbols}
    {Γ : List NamedTy} {t : Nat} {a : NamedTy} (ha : a.localType)
    (d : ∀ names ρ e, Derives B truth (envRoster (Γ.map (localPred s names ρ)) e NTerm.var)
      (comp s (localPred s names ρ a) (.num t) e NTerm.var)) : WitnessedSource B truth s Γ t a := by
  intro names ρ e k W
  have hd : Derives B truth (structuredGood s a names ρ k W::envRoster (Γ.map (localPred s names ρ)) e NTerm.var) (comp s (localPred s names ρ a) (.num t) e NTerm.var) := weaken (fun _ hm=>List.mem_cons_of_mem _ hm) (d names ρ e)
  have hg' : Derives B truth (structuredGood s a names ρ k W::envRoster (Γ.map (localPred s names ρ)) e NTerm.var) (inst (good s (localPred s names ρ a)) k NTerm.var) := by
    rw [structuredGoodLocal _ _ ha,witnessedGoodLocal _ _ ha]
    exact hyp List.mem_cons_self
  exact compElim s _ _ _ _ _ _ hd hg'

#print axioms WitnessedSource.localComp
#print axioms WitnessedSource.fromLocal
end ParameterFreeReaders.Buchholz.ID.Candidates
