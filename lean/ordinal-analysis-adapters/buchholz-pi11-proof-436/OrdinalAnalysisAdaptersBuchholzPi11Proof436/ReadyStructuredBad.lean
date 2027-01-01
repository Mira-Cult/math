import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyWitnessStructural
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
variable {B : Bank} {truth : Nat→List Nat→Bool}
abbrev ReadyFormulaEquiv (h : PR 2) (p : PR 3) (B : Bank) (truth : Nat→List Nat→Bool) (A C : Formula) :=
  {d : FormulaEquiv B truth A C // d.ready h p}
namespace ReadyFormulaEquiv
variable {h : PR 2} {p : PR 3}
def refl (A : Formula) : ReadyFormulaEquiv h p B truth A A :=
  ⟨formulaEquivRefl A,formulaEquivRefl_ready _ _ _⟩
def neg {A C : Formula} (d : ReadyFormulaEquiv h p B truth A C) :
    ReadyFormulaEquiv h p B truth A.neg C.neg :=
  ⟨formulaEquivNeg d.val,formulaEquivNeg_ready _ _ _ d.property⟩
def conj {A C D E : Formula} (a : ReadyFormulaEquiv h p B truth A C) (b : ReadyFormulaEquiv h p B truth D E) :
    ReadyFormulaEquiv h p B truth (.conj A D) (.conj C E) :=
  ⟨formulaEquivConj a.val b.val,formulaEquivConj_ready _ _ _ _ a.property b.property⟩
def disj {A C D E : Formula} (a : ReadyFormulaEquiv h p B truth A C) (b : ReadyFormulaEquiv h p B truth D E) :
    ReadyFormulaEquiv h p B truth (.disj A D) (.disj C E) :=
  ⟨formulaEquivDisj a.val b.val,formulaEquivDisj_ready _ _ _ _ a.property b.property⟩
def all {A C : Formula} (d : ReadyFormulaEquiv h p B truth A C) :
    ReadyFormulaEquiv h p B truth (.all A) (.all C) :=
  ⟨formulaEquivAll d.val,formulaEquivAll_ready _ _ _ d.property⟩
def ex {A C : Formula} (d : ReadyFormulaEquiv h p B truth A C) :
    ReadyFormulaEquiv h p B truth (.ex A) (.ex C) :=
  ⟨formulaEquivEx d.val,formulaEquivEx_ready _ _ _ d.property⟩
def read {A C : Formula} (e : InstEquiv B truth A C) (v : NTerm) (he : e.ready h p) :
    ReadyFormulaEquiv h p B truth (Candidates.read A v) (Candidates.read C v) :=
  ⟨readEquiv e v,readEquiv_ready _ _ _ _ he⟩
def good (s : RuntimeSymbols) (C : NamedTy) (names ρ τ : Nat→Formula)
    (k : NTerm) (W V : WitnessData)
    (d : ReadyFormulaEquiv h p B truth
      (structuredBad s C (shiftPred ∘ names) (shiftPred ∘ ρ) (.var 0) W)
      (structuredBad s C (shiftPred ∘ names) (shiftPred ∘ τ) (.var 0) V)) :
    ReadyFormulaEquiv h p B truth (structuredGood s C names ρ k W) (structuredGood s C names τ k V) :=
  ⟨goodEquivFromBad s C names ρ τ k W V d.val,goodEquivFromBad_ready _ _ _ _ _ _ _ _ _ _ _ d.property⟩
end ReadyFormulaEquiv
noncomputable def structuredBadEquivReady (h : PR 2) (p : PR 3) (s : RuntimeSymbols) (A : NamedTy) (ha : A.general)
    (names ρ τ : Nat→Formula) (e : ∀ i,InstEquiv B truth (ρ i) (τ i)) (he : ∀ i,(e i).ready h p)
    (v : NTerm) {W V : WitnessData} (d : WitnessEquiv B truth W V) (hd : d.ready h p) :
    ReadyFormulaEquiv h p B truth (structuredBad s A names ρ v W) (structuredBad s A names τ v V) := by
  induction A generalizing names ρ τ v W V with
  | nat | named=>exact ReadyFormulaEquiv.refl _
  | var i=>exact ReadyFormulaEquiv.neg (ReadyFormulaEquiv.read (e i) v (he i))
  | arr A C _ ih=>
    by_cases hl : (NamedTy.arr A C).localType
    · rw [structuredBadLocal _ _ hl,structuredBadLocal _ _ hl]
      exact ReadyFormulaEquiv.neg (ReadyFormulaEquiv.read (localPredEquiv _ _ _ _ e _ hl) v (localPredEquiv_ready _ _ _ _ _ _ _ _ _ he))
    · have hh : localBool (.arr A C)=false := by
        cases hh':localBool (.arr A C) with
        | false=>rfl
        | true=>exact False.elim (hl ((localBoolExact _).mp hh'))
      cases d with
      | dummy | poly _ _ _=>
        simp only [structuredBad,hh,Bool.false_eq_true,↓reduceIte]
        exact ReadyFormulaEquiv.refl _
      | arr eArg eK eW=>
        rw [structuredArr _ _ _ hl,structuredArr _ _ _ hl]
        apply ReadyFormulaEquiv.disj (ReadyFormulaEquiv.refl _)
        apply ReadyFormulaEquiv.ex
        unfold arrFailureA
        apply ReadyFormulaEquiv.ex
        unfold arrFailureK
        apply ReadyFormulaEquiv.conj (ReadyFormulaEquiv.read (instEquivParam (instEquivParam eArg _) _) (.var 1)
          (instEquivParam_ready _ _ _ _ (instEquivParam_ready _ _ _ _ hd.1)))
        apply ReadyFormulaEquiv.conj (ReadyFormulaEquiv.read (instEquivParam (instEquivParam eK _) _) (.var 0)
          (instEquivParam_ready _ _ _ _ (instEquivParam_ready _ _ _ _ hd.2.1)))
        apply ReadyFormulaEquiv.conj
          (ReadyFormulaEquiv.read (localPredEquiv s _ _ _ (shiftAssignmentEquiv (shiftAssignmentEquiv e)) A ha.1) (.var 1)
            (localPredEquiv_ready _ _ _ _ _ _ _ _ _ (fun i=>shiftAssignmentEquiv_ready _ _ _ (fun j=>shiftAssignmentEquiv_ready _ _ _ he j) i)))
        apply ReadyFormulaEquiv.conj _ (ReadyFormulaEquiv.refl _)
        apply ReadyFormulaEquiv.good
        exact ih ha.2 _ _ _ (shiftAssignmentEquiv (shiftAssignmentEquiv (shiftAssignmentEquiv e)))
          (fun i=>shiftAssignmentEquiv_ready _ _ _ (fun j=>shiftAssignmentEquiv_ready _ _ _ (fun k=>shiftAssignmentEquiv_ready _ _ _ he k) j) i) _
          ((eW.subst (subLift shiftNum)).subst (subLift shiftNum))
          (WitnessEquiv.subst_ready _ _ _ _ (WitnessEquiv.subst_ready _ _ _ _ hd.2.2))
  | all C ih=>
    cases d with
    | dummy | arr _ _ _=>exact ReadyFormulaEquiv.refl _
    | poly eU eK eW=>
      rw [structuredPoly,structuredPoly]
      apply ReadyFormulaEquiv.disj (ReadyFormulaEquiv.refl _)
      apply ReadyFormulaEquiv.ex
      unfold polyFailureBody
      apply ReadyFormulaEquiv.conj (ReadyFormulaEquiv.read (instEquivParam eK _) (.var 0)
        (instEquivParam_ready _ _ _ _ hd.2.1))
      apply ReadyFormulaEquiv.conj _ (ReadyFormulaEquiv.refl _)
      apply ReadyFormulaEquiv.good
      exact ih ha _ _ _ (shiftAssignmentEquiv (extendAssignmentEquiv (instEquivParam eU _) (shiftAssignmentEquiv e)))
        (fun i=>shiftAssignmentEquiv_ready _ _ _ (fun j=>extendAssignmentEquiv_ready _ _ _ _
          (instEquivParam_ready _ _ _ _ hd.1) (fun k=>shiftAssignmentEquiv_ready _ _ _ he k) j) i) _
        (eW.subst (subLift shiftNum)) (WitnessEquiv.subst_ready _ _ _ _ hd.2.2)
#print axioms structuredBadEquivReady
end ParameterFreeReaders.Buchholz.ID.Candidates
