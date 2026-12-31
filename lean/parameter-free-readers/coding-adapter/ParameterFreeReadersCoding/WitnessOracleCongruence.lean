import ParameterFreeReadersCoding.WitnessOracleEquiv
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
variable {B : Bank} {truth : Nat→List Nat→Bool}
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp)

def FormulaEquiv (B : Bank) (truth : Nat→List Nat→Bool) (A C : Formula) : Type :=
  Derives B truth [A] C × Derives B truth [C] A

def formulaEquivRefl (A : Formula) : FormulaEquiv B truth A A :=
  ⟨hyp List.mem_cons_self,hyp List.mem_cons_self⟩

def formulaEquivNeg {A C : Formula} (d : FormulaEquiv B truth A C) :
    FormulaEquiv B truth A.neg C.neg :=
  ⟨impliesContra d.2,impliesContra d.1⟩

def formulaEquivConj {A C D E : Formula} (a : FormulaEquiv B truth A C)
    (b : FormulaEquiv B truth D E) : FormulaEquiv B truth (.conj A D) (.conj C E) :=
  ⟨impliesTrans (mapConjLeft _ _ _ a.1) (mapConjRight _ _ _ b.1),
    impliesTrans (mapConjLeft _ _ _ a.2) (mapConjRight _ _ _ b.2)⟩

def formulaEquivDisj {A C D E : Formula} (a : FormulaEquiv B truth A C)
    (b : FormulaEquiv B truth D E) : FormulaEquiv B truth (.disj A D) (.disj C E) :=
  ⟨impliesTrans (mapDisjLeft _ _ _ a.1) (mapDisjRight _ _ _ b.1),
    impliesTrans (mapDisjLeft _ _ _ a.2) (mapDisjRight _ _ _ b.2)⟩

def formulaEquivAll {A C : Formula} (d : FormulaEquiv B truth A C) :
    FormulaEquiv B truth (.all A) (.all C) :=
  ⟨mapAll _ _ d.1,mapAll _ _ d.2⟩

def formulaEquivEx {A C : Formula} (d : FormulaEquiv B truth A C) :
    FormulaEquiv B truth (.ex A) (.ex C) :=
  ⟨mapEx _ _ d.1,mapEx _ _ d.2⟩

def readEquiv {A C : Formula} (e : InstEquiv B truth A C) (v : NTerm) :
    FormulaEquiv B truth (read A v) (read C v) :=
  ⟨e.1 v NTerm.var,e.2 v NTerm.var⟩

noncomputable def localPredEquiv (s : RuntimeSymbols) (names ρ τ : Nat→Formula)
    (e : ∀ i,InstEquiv B truth (ρ i) (τ i)) (A : NamedTy) (ha : A.localType) :
    InstEquiv B truth (localPred s names ρ A) (localPred s names τ A) := by
  induction A with
  | nat | named=>exact instEquivRefl _
  | var i=>exact e i
  | arr A C ihA ihC=>
    let d:=ihA ha.1
    let g:=ihC ha.2
    exact ⟨arrowVariance s d.2 g.1,arrowVariance s d.1 g.2⟩
  | all C=>exact False.elim ha

def shiftAssignmentEquiv {ρ τ : Nat→Formula}
    (e : ∀ i,InstEquiv B truth (ρ i) (τ i)) :
    ∀ i,InstEquiv B truth ((shiftPred ∘ ρ) i) ((shiftPred ∘ τ) i) :=
  fun i=>instEquivParam (e i) _

def extendAssignmentEquiv {ρ τ : Nat→Formula} {U V : Formula}
    (eU : InstEquiv B truth U V) (e : ∀ i,InstEquiv B truth (ρ i) (τ i)) :
    ∀ i,InstEquiv B truth (extendAssignment U ρ i) (extendAssignment V τ i)
  | 0=>eU
  | i+1=>e i

def goodEquivFromBad (s : RuntimeSymbols) (C : NamedTy) (names ρ τ : Nat→Formula)
    (k : NTerm) (W V : WitnessData)
    (d : FormulaEquiv B truth
      (structuredBad s C (shiftPred ∘ names) (shiftPred ∘ ρ) (.var 0) W)
      (structuredBad s C (shiftPred ∘ names) (shiftPred ∘ τ) (.var 0) V)) :
    FormulaEquiv B truth (structuredGood s C names ρ k W) (structuredGood s C names τ k V) :=
  formulaEquivAll (formulaEquivDisj d (formulaEquivRefl _))

/-- Actual object derivations preserving full structured bad-witness
formulas under logically equivalent assignments and witness columns,
at arbitrary parameter values and with arbitrary mixed variance. -/
noncomputable def structuredBadEquiv (s : RuntimeSymbols) (A : NamedTy) (ha : A.general)
    (names ρ τ : Nat→Formula) (e : ∀ i,InstEquiv B truth (ρ i) (τ i))
    (v : NTerm) {W V : WitnessData} (d : WitnessEquiv B truth W V) :
    FormulaEquiv B truth (structuredBad s A names ρ v W) (structuredBad s A names τ v V) := by
  induction A generalizing names ρ τ v W V with
  | nat | named=>exact formulaEquivRefl _
  | var i=>exact formulaEquivNeg (readEquiv (e i) v)
  | arr A C _ ih=>
    by_cases hl : (NamedTy.arr A C).localType
    · rw [structuredBadLocal _ _ hl,structuredBadLocal _ _ hl]
      exact formulaEquivNeg (readEquiv (localPredEquiv _ _ _ _ e _ hl) v)
    · have h : localBool (.arr A C)=false := by
        cases hh:localBool (.arr A C) with
        | false=>rfl
        | true=>exact False.elim (hl ((localBoolExact _).mp hh))
      cases d with
      | dummy | poly _ _ _=>
        simp only [structuredBad,h,Bool.false_eq_true,↓reduceIte]
        exact formulaEquivRefl _
      | arr eArg eK eW=>
        rw [structuredArr _ _ _ hl,structuredArr _ _ _ hl]
        apply formulaEquivDisj (formulaEquivRefl _)
        apply formulaEquivEx
        unfold arrFailureA
        apply formulaEquivEx
        unfold arrFailureK
        apply formulaEquivConj (readEquiv (instEquivParam (instEquivParam eArg _) _) (.var 1))
        apply formulaEquivConj (readEquiv (instEquivParam (instEquivParam eK _) _) (.var 0))
        apply formulaEquivConj
          (readEquiv (localPredEquiv s _ _ _ (shiftAssignmentEquiv (shiftAssignmentEquiv e)) A ha.1) (.var 1))
        apply formulaEquivConj _ (formulaEquivRefl _)
        apply goodEquivFromBad
        exact ih ha.2 _ _ _ (shiftAssignmentEquiv (shiftAssignmentEquiv (shiftAssignmentEquiv e))) _
          ((eW.subst (subLift shiftNum)).subst (subLift shiftNum))
  | all C ih=>
    cases d with
    | dummy | arr _ _ _=>exact formulaEquivRefl _
    | poly eU eK eW=>
      rw [structuredPoly,structuredPoly]
      apply formulaEquivDisj (formulaEquivRefl _)
      apply formulaEquivEx
      unfold polyFailureBody
      apply formulaEquivConj (readEquiv (instEquivParam eK _) (.var 0))
      apply formulaEquivConj _ (formulaEquivRefl _)
      apply goodEquivFromBad
      exact ih ha _ _ _ (shiftAssignmentEquiv (extendAssignmentEquiv (instEquivParam eU _) (shiftAssignmentEquiv e))) _
        (eW.subst (subLift shiftNum))

/-- Any supplied structured bad witness entails the original single
oracle formula for its normalized packed code. This is the actual
syntactic premise needed by the mixed-variance analytic-tree proof. -/
noncomputable def structuredPackBad (history : PR 2) (p : PR 3) (s : RuntimeSymbols)
    (A : NamedTy) (ha : A.general) (names ρ : Nat→Formula) (v : NTerm) (W : WitnessData) :
    Derives B (runtimeTruth history p) [structuredBad s A names ρ v W]
      (badWitness s A names ρ v (packWitness (normalizeWitness A W))) := by
  rw [←unpackBadExact]
  apply impliesTrans (badShapeNormalize _ _ _ _ _ _)
  exact (structuredBadEquiv s A ha names ρ ρ (fun i=>instEquivRefl _) v
    (packedNormalizedEquiv history p A W)).2

#print axioms structuredBadEquiv
#print axioms structuredPackBad
end ParameterFreeReaders.Buchholz.ID.Candidates
