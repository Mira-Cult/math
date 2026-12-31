import ParameterFreeReadersCoding.StructuredWitnessRules
import ParameterFreeReadersCoding.PolySourceTransitions
import ParameterFreeReadersCoding.AppCandidateRule
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
open PRSource (graphAtom graphRename graphBody)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp theoremIn orLeft orRight orElim weaken)
open _root_.ParameterFreeReaders.Buchholz.ID.ND (mergeDisj)
variable {B : Bank} {truth : Nat→List Nat→Bool}

theorem localImplGeneral (a : NamedTy) (h : a.localType) : a.general := by
  induction a with
  | nat | var | named=>trivial
  | arr a b ia ib=>exact ⟨h.1,ib h.2⟩
  | all a=>exact False.elim h

theorem generalSubst (a : NamedTy) (ha : a.general) (σ : Nat→NamedTy) (hσ : ∀ i,(σ i).localType) :
    (a.subst σ).general := by
  induction a generalizing σ with
  | nat | named=>trivial
  | var i=>exact localImplGeneral _ (hσ i)
  | arr A C ia ic=>exact ⟨(localSubstIff A σ hσ).mpr ha.1,ic ha.2 σ hσ⟩
  | all C ic=>exact ic ha (NamedTy.liftSub σ) (liftLocalSub σ hσ)

def specializationSub (D : NamedTy) : Nat→NamedTy
  | 0=>D
  | i+1=>.var i

theorem specializationLocal (D : NamedTy) (hd : D.localType) : ∀ i,(specializationSub D i).localType := by
  intro i; cases i with | zero=>exact hd | succ i=>trivial

theorem instantiatedGeneral (C D : NamedTy) (hc : C.general) (hd : D.localType) : (C.instantiate D).general :=
  generalSubst C hc (specializationSub D) (specializationLocal D hd)

theorem specializationGood (s : RuntimeSymbols) (C D : NamedTy) (hc : C.general) (hd : D.localType)
    (names ρ : Nat→Formula) (k : NTerm) (W : WitnessData) :
    structuredGood s (C.instantiate D) names ρ k W=
      structuredGood s C names (extendAssignment (localPred s names ρ D) ρ) k W := by
  change structuredGood s (C.subst (specializationSub D)) names ρ k W=_
  rw [structuredGoodSubst s C hc _ (specializationLocal D hd)]
  congr 1
  funext i; cases i <;> rfl

theorem structuredGoodRename (s : RuntimeSymbols) (a : NamedTy) (ha : a.general) (names ρ : Nat→Formula) (k : NTerm) (W : WitnessData) :
    (structuredGood s a names ρ k W).rename Nat.succ=
      structuredGood s a (shiftPred ∘ names) (shiftPred ∘ ρ) (k.rename Nat.succ) W.shiftFamily := by
  rw [Formula.rename_as_subst,structuredGoodNumSubst _ _ ha]
  rw [NTerm.rename_as_subst]
  rfl

def singletonPred (k : NTerm) : Formula := .arith eqSymbol [.var 0,k.rename Nat.succ] true

theorem readSingleton (k : NTerm) : read (singletonPred k) k=.arith eqSymbol [k,k] true := by
  simp only [read,inst,singletonPred,Formula.subst,List.map_cons,List.map_nil]
  rw [NTerm.rename_subst]
  change Formula.arith eqSymbol [k,k.subst NTerm.var] true=Formula.arith eqSymbol [k,k] true
  rw [NTerm.subst_var]

def singletonWitness (history : PR 2) (p : PR 3) (k : NTerm) (Γ : Sequent) :
    Derives B (runtimeTruth history p) Γ (read (singletonPred k) k) := by
  rw [readSingleton]
  exact theoremIn (.arithmetic eqSymbol [k,k] true (fun env=>(truthEq _ _ _ _).mpr rfl))

/-- Actual classical source excluded middle, without a semantic truth
assumption. -/
def em (Γ : Sequent) (A : Formula) : Derives B truth Γ (.disj A A.neg) :=
  mergeDisj _ _ _ (.weaken (by simp [Sequent.Sub]) (.identity A))

def specWitness (s : RuntimeSymbols) (D : NamedTy) (names ρ : Nat→Formula) (k : NTerm) (W : WitnessData) : WitnessData :=
  .poly (shiftPred (localPred s names ρ D)) (singletonPred (k.rename Nat.succ)) W.shiftFamily

/-- Literal witnessed-good opening frame. A single fixed arithmetic
assignment D and the supplied body witness build the negative witness
for every bad return of the polymorphic value. -/
def openingGoodCore (history : PR 2) (p : PR 3) (i : Nat) (C D : NamedTy) (hc : C.general) (hd : D.localType)
    (names ρ : Nat→Formula) (k q : NTerm) (W : WitnessData)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p)
      [structuredGood (codedRuntimeSymbols i) (C.instantiate D) names ρ k W,graphAtom openFramePR [k] q]
      (structuredGood (codedRuntimeSymbols i) (.all C) names ρ q (specWitness (codedRuntimeSymbols i) D names ρ k W)) := by
  let s := codedRuntimeSymbols i
  apply structuredGoodIntro
  simp only [List.map_cons,List.map_nil,structuredGoodRename _ _ (instantiatedGeneral C D hc hd),graphRename]
  let names' := shiftPred ∘ names
  let ρ' := shiftPred ∘ ρ
  let k' := k.rename Nat.succ
  let q' := q.rename Nat.succ
  let U := shiftPred (localPred s names ρ D)
  let W' := W.shiftFamily
  let G := graphAtom openFramePR [k'] q'
  let H := structuredGood s (C.instantiate D) names' ρ' k' W'
  let Γ : Sequent := [H,G]
  let Bad := structuredBad s (.all C) names' ρ' (.var 0) (.poly U (singletonPred k') W')
  let R := retOK s (.var 0) q'
  let O := openOK s (.var 0) k'
  change Derives B (runtimeTruth history p) Γ (.disj Bad R)
  apply orElim (em Γ O)
  · have hO : Derives B (runtimeTruth history p) (O::Γ) O := hyp List.mem_cons_self
    have hg : Derives B (runtimeTruth history p) (O::Γ) G := hyp (by simp [Γ])
    have hr := useBack [G] (openReturnBack history p i hB hi (.var 0) k' q') hO
      (by intro a ha; have e:=List.mem_singleton.mp ha; subst a; exact hg)
    exact orRight hr
  · have hO : Derives B (runtimeTruth history p) (O.neg::Γ) O.neg := hyp List.mem_cons_self
    have hH : Derives B (runtimeTruth history p) (O.neg::Γ) H := hyp (by simp [Γ])
    have hW : Derives B (runtimeTruth history p) (O.neg::Γ) (structuredGood s C names' (extendAssignment U ρ') k' W') := by
      unfold H at hH
      rw [specializationGood _ _ _ hc hd] at hH
      rw [←shiftLocal s names ρ D hd] at hH
      exact hH
    have hBad := polyWitnessIntro s C hc names' ρ' (.var 0) k' U (singletonPred k') W' (O.neg::Γ)
      (singletonWitness history p k' _) hW hO
    exact orLeft hBad

#print axioms openingGoodCore
end ParameterFreeReaders.Buchholz.ID.Candidates
