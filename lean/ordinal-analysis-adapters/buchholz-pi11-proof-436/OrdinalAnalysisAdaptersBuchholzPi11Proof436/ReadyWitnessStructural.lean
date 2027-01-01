import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyWitnessEquiv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
variable {B : Bank} {truth : Nat→List Nat→Bool}
theorem WitnessEquiv.trans_ready {A C E : WitnessData} (d : WitnessEquiv B truth A C) (e : WitnessEquiv B truth C E)
    (h : PR 2) (p : PR 3) (hd : d.ready h p) (he : e.ready h p) : (d.trans e).ready h p := by
  induction d generalizing E with
  | dummy=>cases e; trivial
  | arr hA hK hW ih=>
    cases e with
    | arr gA gK gW=>
      exact ⟨instEquivTrans_ready _ _ _ _ hd.1 he.1,instEquivTrans_ready _ _ _ _ hd.2.1 he.2.1,ih _ hd.2.2 he.2.2⟩
  | poly hA hK hW ih=>
    cases e with
    | poly gA gK gW=>
      exact ⟨instEquivTrans_ready _ _ _ _ hd.1 he.1,instEquivTrans_ready _ _ _ _ hd.2.1 he.2.1,ih _ hd.2.2 he.2.2⟩
theorem WitnessEquiv.subst_ready {A C : WitnessData} (d : WitnessEquiv B truth A C) (σ : Nat→NTerm)
    (h : PR 2) (p : PR 3) (hd : d.ready h p) : (d.subst σ).ready h p := by
  induction d generalizing σ with
  | dummy=>trivial
  | arr hA hK hW ih=>exact ⟨instEquivParam_ready _ _ _ _ hd.1,instEquivParam_ready _ _ _ _ hd.2.1,ih _ hd.2.2⟩
  | poly hA hK hW ih=>exact ⟨instEquivParam_ready _ _ _ _ hd.1,instEquivParam_ready _ _ _ _ hd.2.1,ih _ hd.2.2⟩
theorem sliceEquiv_ready {A C : Formula} (d : InstEquiv B truth A C) (tag : NTerm)
    (h : PR 2) (p : PR 3) (hd : d.ready h p) : (sliceEquiv d tag).ready h p := by
  constructor <;> intro x ρ <;> unfold sliceEquiv <;>
    repeat' first
    | strip_ready_cast
    | apply mapEx_ready
    | apply mapConjRight_ready
    | exact hd.1 _ _
    | exact hd.2 _ _
    | simp [instSlice]
theorem unpackWitnessEquivReady (A : NamedTy) {W V : Formula} (d : InstEquiv B truth W V)
    (h : PR 2) (p : PR 3) (hd : d.ready h p) : Nonempty {e : WitnessEquiv B truth (unpackWitness A W) (unpackWitness A V) // e.ready h p} := by
  induction A generalizing W V with
  | nat | var | named=>exact ⟨⟨.dummy,True.intro⟩⟩
  | arr A C _ ihC=>
    cases e:localBool (.arr A C) with
    | true=>
      have hW : unpackWitness (.arr A C) W=.dummy := by simp [unpackWitness,e]
      have hV : unpackWitness (.arr A C) V=.dummy := by simp [unpackWitness,e]
      rw [hW,hV]
      exact ⟨⟨.dummy,True.intro⟩⟩
    | false=>
      have hW : unpackWitness (.arr A C) W=.arr (slice W (.num 0)) (slice W (.num 1)) (unpackWitness C (slice (shiftPred (slice W (.num 2))) (.var 0))) := by simp [unpackWitness,e]
      have hV : unpackWitness (.arr A C) V=.arr (slice V (.num 0)) (slice V (.num 1)) (unpackWitness C (slice (shiftPred (slice V (.num 2))) (.var 0))) := by simp [unpackWitness,e]
      rw [hW,hV]
      let a:=sliceEquiv d (.num 0)
      let k:=sliceEquiv d (.num 1)
      let w:=sliceEquiv (instEquivParam (sliceEquiv d (.num 2)) (fun n=>NTerm.var (n+1))) (.var 0)
      have hw : w.ready h p := sliceEquiv_ready _ _ _ _ (instEquivParam_ready _ _ _ _ (sliceEquiv_ready _ _ _ _ hd))
      obtain ⟨⟨q,hq⟩⟩:=ihC w hw
      exact ⟨⟨.arr a k q, sliceEquiv_ready _ _ _ _ hd,sliceEquiv_ready _ _ _ _ hd,hq⟩⟩
  | all C ih=>
    let a:=sliceEquiv d (.num 0)
    let k:=sliceEquiv d (.num 1)
    let w:=sliceEquiv (instEquivParam (sliceEquiv d (.num 2)) (fun n=>NTerm.var (n+1))) (.var 0)
    have hw : w.ready h p := sliceEquiv_ready _ _ _ _ (instEquivParam_ready _ _ _ _ (sliceEquiv_ready _ _ _ _ hd))
    obtain ⟨⟨q,hq⟩⟩:=ih w hw
    exact ⟨⟨.poly a k q,sliceEquiv_ready _ _ _ _ hd,sliceEquiv_ready _ _ _ _ hd,hq⟩⟩
theorem localPredEquiv_ready (s : RuntimeSymbols) (names ρ τ : Nat→Formula)
    (e : ∀ i,InstEquiv B truth (ρ i) (τ i)) (A : NamedTy) (ha : A.localType)
    (h : PR 2) (p : PR 3) (he : ∀ i,(e i).ready h p) : (localPredEquiv s names ρ τ e A ha).ready h p := by
  induction A with
  | nat | named=>exact instEquivRefl_ready _ _ _
  | var i=>exact he i
  | arr A C ihA ihC=>
    constructor <;> intro v σ <;> apply arrowVariance_ready <;>
      first
      | exact (ihA ha.1).1
      | exact (ihA ha.1).2
      | exact (ihC ha.2).1
      | exact (ihC ha.2).2
  | all C=>exact False.elim ha

theorem shiftAssignmentEquiv_ready {ρ τ : Nat→Formula}
    (e : ∀ i,InstEquiv B truth (ρ i) (τ i)) (h : PR 2) (p : PR 3)
    (he : ∀ i,(e i).ready h p) (i : Nat) : (shiftAssignmentEquiv e i).ready h p :=
  instEquivParam_ready _ _ _ _ (he i)
theorem extendAssignmentEquiv_ready {ρ τ : Nat→Formula} {U V : Formula}
    (eU : InstEquiv B truth U V) (e : ∀ i,InstEquiv B truth (ρ i) (τ i)) (h : PR 2) (p : PR 3)
    (hU : eU.ready h p) (he : ∀ i,(e i).ready h p) (i : Nat) : (extendAssignmentEquiv eU e i).ready h p := by
  cases i <;> first | exact hU | exact he _
theorem goodEquivFromBad_ready (s : RuntimeSymbols) (C : NamedTy) (names ρ τ : Nat→Formula)
    (k : NTerm) (W V : WitnessData)
    (d : FormulaEquiv B truth
      (structuredBad s C (shiftPred ∘ names) (shiftPred ∘ ρ) (.var 0) W)
      (structuredBad s C (shiftPred ∘ names) (shiftPred ∘ τ) (.var 0) V))
    (h : PR 2) (p : PR 3) (hd : d.ready h p) :
    (goodEquivFromBad s C names ρ τ k W V d).ready h p := by
  apply formulaEquivAll_ready
  apply formulaEquivDisj_ready
  · exact hd
  · apply formulaEquivRefl_ready
#print axioms localPredEquiv_ready
end ParameterFreeReaders.Buchholz.ID.Candidates
