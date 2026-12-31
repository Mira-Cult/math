import ParameterFreeReadersCoding.EnvironmentExtension
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
open PRSource (graphAtom graphRename)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp)
variable {B : Bank}

def envRosterFrom (j : Nat) (cs : List Formula) (e : NTerm) (ρ : Nat→NTerm) : Sequent :=
  match cs with
  | []=>[]
  | C::cs=>entry j C e ρ::envRosterFrom (j+1) cs e ρ

def envRoster (cs : List Formula) (e : NTerm) (ρ : Nat→NTerm) : Sequent := envRosterFrom 0 cs e ρ

theorem envRosterFromRename (j : Nat) (cs : List Formula) (e : NTerm) (ρ : Nat→NTerm) (r : Nat→Nat) :
    (envRosterFrom j cs e ρ).map (Formula.rename r)=envRosterFrom j cs (e.rename r) (fun i=>(ρ i).rename r) := by
  induction cs generalizing j with
  | nil=>rfl
  | cons C cs ih=>simp only [envRosterFrom,List.map_cons,entryRename,ih]

theorem envRosterRename (cs : List Formula) (e : NTerm) (ρ : Nat→NTerm) (r : Nat→Nat) :
    (envRoster cs e ρ).map (Formula.rename r)=envRoster cs (e.rename r) (fun i=>(ρ i).rename r) := envRosterFromRename _ _ _ _ _

theorem envRosterFromMember (j n : Nat) (cs : List Formula) (C : Formula) (e : NTerm) (ρ : Nat→NTerm)
    (h : cs[n]?=some C) : entry (j+n) C e ρ∈envRosterFrom j cs e ρ := by
  induction cs generalizing j n with
  | nil=>simp at h
  | cons a cs ih=>
    cases n with
    | zero=>
      simp at h; subst C; exact List.mem_cons_self
    | succ n=>
      apply List.mem_cons_of_mem
      rw [show j+(n+1)=j+1+n by omega]
      exact ih (j+1) n (by simpa using h)

theorem envRosterMember (n : Nat) (cs : List Formula) (C : Formula) (e : NTerm) (ρ : Nat→NTerm)
    (h : cs[n]?=some C) : entry n C e ρ∈envRoster cs e ρ := by
  simpa [envRoster] using envRosterFromMember 0 n cs C e ρ h

/-- Actual source proof for every shifted environment entry, computed
recursively from the previous finite candidate roster. -/
def extendEntries (history : PR 2) (p : PR 3) (cs : List Formula) (j : Nat) (a e e' : NTerm) (ρ : Nat→NTerm)
    (Γ : Sequent) (hcons : Derives B (runtimeTruth history p) Γ (graphAtom envConsPR [a,e] e'))
    (old : ∀ g∈envRosterFrom j cs e ρ,Derives B (runtimeTruth history p) Γ g) :
    ∀ g∈envRosterFrom (j+1) cs e' ρ,Derives B (runtimeTruth history p) Γ g :=
  match cs with
  | []=>fun g hg=>False.elim (by simp [envRosterFrom] at hg)
  | C::cs=>fun g hg=>by
    by_cases h : g=entry (j+1) C e' ρ
    · subst g
      have hprev := old (entry j C e ρ) List.mem_cons_self
      apply useSequent [entry j C e ρ,graphAtom envConsPR [a,e] e'] (entryConsSuccCore history p j C a e e' ρ)
      intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      by_cases he : q=entry j C e ρ
      · subst q; exact hprev
      · have heq:=hq.resolve_left he; subst q; exact hcons
    · exact extendEntries history p cs (j+1) a e e' ρ Γ hcons
        (fun g hm=>old g (List.mem_cons_of_mem _ hm)) g ((List.mem_cons.mp hg).resolve_left h)

def extendRoster (history : PR 2) (p : PR 3) (A : Formula) (cs : List Formula) (a e e' : NTerm) (ρ : Nat→NTerm)
    (Γ : Sequent) (hcons : Derives B (runtimeTruth history p) Γ (graphAtom envConsPR [a,e] e'))
    (ha : Derives B (runtimeTruth history p) Γ (inst A a ρ))
    (old : ∀ g∈envRoster cs e ρ,Derives B (runtimeTruth history p) Γ g) :
    ∀ g∈envRoster (A::cs) e' ρ,Derives B (runtimeTruth history p) Γ g := by
  intro g hg
  by_cases h : g=entry 0 A e' ρ
  · subst g
    apply useSequent [inst A a ρ,graphAtom envConsPR [a,e] e'] (entryConsZeroCore history p A a e e' ρ)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    by_cases he : q=inst A a ρ
    · subst q; exact ha
    · have heq:=hq.resolve_left he; subst q; exact hcons
  · exact extendEntries history p cs 0 a e e' ρ Γ hcons old g ((List.mem_cons.mp hg).resolve_left h)

/-- Construct the universal body hypothesis of the local lambda rule
from the actual recursively provided source proof for its body. -/
def bodyHypFrom (history : PR 2) (p : PR 3) (i t : Nat) (A C : Formula) (cs : List Formula) (e : NTerm) (ρ : Nat→NTerm)
    (sub : ∀ e' ρ', Derives B (runtimeTruth history p) (envRoster (A::cs) e' ρ')
      (comp (codedRuntimeSymbols i) C (.num t) e' ρ')) :
    Derives B (runtimeTruth history p) (envRoster cs e ρ) (bodyHyp (codedRuntimeSymbols i) A C t e ρ) := by
  let s := codedRuntimeSymbols i
  unfold bodyHyp envHyp
  apply _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND.allIntro
  apply _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND.impIntro
  apply _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND.allIntro
  apply _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND.impIntro
  simp only [List.map_cons,instRename,envRosterRename]
  let e' := (e.rename Nat.succ).rename Nat.succ
  let ρ' := shiftAssignment (shiftAssignment ρ)
  let G := graphAtom envConsPR [.var 1,e'] (.var 0)
  let H := inst A (.var 1) ρ'
  let Γ : Sequent := G::H::envRoster cs e' ρ'
  change Derives B (runtimeTruth history p) Γ (comp s C (.num t) (.var 0) ρ')
  have hG : Derives B (runtimeTruth history p) Γ G := hyp (by simp [Γ])
  have hH : Derives B (runtimeTruth history p) Γ H := hyp (by simp [Γ])
  have hR : ∀ g∈envRoster cs e' ρ',Derives B (runtimeTruth history p) Γ g :=
    fun g hg=>hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg))
  exact useSequent _ (sub (.var 0) ρ') (extendRoster history p A cs (.var 1) e' (.var 0) ρ' Γ hG hH hR)

#print axioms extendRoster
#print axioms bodyHypFrom
end ParameterFreeReaders.Buchholz.ID.Candidates
