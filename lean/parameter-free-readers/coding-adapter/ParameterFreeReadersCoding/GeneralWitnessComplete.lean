import ParameterFreeReadersCoding.GeneralWitnessFormula
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp theoremIn andIntro andLeft andRight)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def goodFromBad (s : RuntimeSymbols) (A : NamedTy) (names ρ : Nat→Formula) (k : NTerm)
    (W : WitnessData)
    (d : Derives B truth [(read (generalPred s (shiftPred ∘ names) (shiftPred ∘ ρ) A) (.var 0)).neg]
      (structuredBad s A (shiftPred ∘ names) (shiftPred ∘ ρ) (.var 0) W)) :
    Derives B truth [read (good s (generalPred s names ρ A)) k]
      (structuredGood s A names ρ k W) := by
  rw [readGeneralGood]
  unfold structuredGood
  exact mapAll _ _ (mapDisjLeft _ _ _ d)

def goodToBad (s : RuntimeSymbols) (A : NamedTy) (names ρ : Nat→Formula) (k : NTerm)
    (W : WitnessData)
    (d : Derives B truth [structuredBad s A (shiftPred ∘ names) (shiftPred ∘ ρ) (.var 0) W]
      (read (generalPred s (shiftPred ∘ names) (shiftPred ∘ ρ) A) (.var 0)).neg) :
    Derives B truth [structuredGood s A names ρ k W]
      (read (good s (generalPred s names ρ A)) k) := by
  rw [readGeneralGood]
  unfold structuredGood
  exact mapAll _ _ (mapDisjLeft _ _ _ d)

def addTrueConj (history : PR 2) (p : PR 3) (F : Formula) :
    Derives B (runtimeTruth history p) [F] (.conj truePred F) :=
  andIntro (theoremIn (.arithmetic eqSymbol [.num 0,.num 0] true (fun _env=>(truthEq _ _ _ _).mpr rfl))) (hyp List.mem_cons_self)

noncomputable def generalWitnessComplete (history : PR 2) (p : PR 3) (s : RuntimeSymbols)
    (A : NamedTy) (ha : A.general) (names ρ : Nat→Formula) (v : NTerm) :
    Derives B (runtimeTruth history p) [(read (generalPred s names ρ A) v).neg]
      (structuredBad s A names ρ v (canonicalWitness A)) := by
  induction A generalizing names ρ v with
  | nat | var | named=>exact hyp List.mem_cons_self
  | arr A C _ ih=>
    by_cases hl : (NamedTy.arr A C).localType
    · rw [structuredBadLocal _ _ hl,generalPredLocal _ _ _ _ hl]
      exact hyp List.mem_cons_self
    · have h : localBool (.arr A C)=false := by
        cases hb:localBool (.arr A C) with
        | false=>rfl
        | true=>exact False.elim (hl ((localBoolExact _).mp hb))
      simp only [canonicalWitness,h,Bool.false_eq_true,↓reduceIte]
      rw [structuredArr _ _ _ hl]
      apply impliesTrans (rawArrComplete s A C ha.1 names ρ v)
      unfold rawArrFailure
      apply mapDisjRight
      apply mapEx
      unfold arrFailureA
      apply mapEx
      unfold arrFailureK rawArrBodyK
      rw [canonicalWitnessFamily,canonicalWitnessFamily]
      change Derives B (runtimeTruth history p) [_] (.conj truePred (.conj truePred _))
      apply impliesTrans _ (addTrueConj history p _)
      apply impliesTrans _ (addTrueConj history p _)
      apply mapConjRight
      apply mapConjLeft
      apply goodFromBad
      exact ih ha.2 _ _ _
  | all C ih=>
    simp only [canonicalWitness]
    rw [structuredPoly,rawPolyFailure]
    apply mapDisjRight
    apply mapEx
    unfold polyFailureBody
    have e : shiftPred (extremum (generalPolar 0 true C))=extremum (generalPolar 0 true C) := extremumFixed _ _
    rw [e,canonicalWitnessFamily]
    change Derives B (runtimeTruth history p) [_] (.conj truePred _)
    apply impliesTrans _ (addTrueConj history p _)
    apply mapConjLeft
    apply goodFromBad
    exact ih ha _ _ _

/-- Minimality of the selected candidate is valid despite arbitrary
nested binders; each other type parameter keeps its supplied value. -/
noncomputable def generalExtremalLower (history : PR 2) (p : PR 3) (s : RuntimeSymbols)
    (names ρ : Nat→Formula) (C : NamedTy)
    (hb : generalPolar 0 true C=true ∨ generalPolar 0 false C=true) (U : Formula) :
    InstImp B (runtimeTruth history p)
      (generalPred s names (extendAssignment (extremum (generalPolar 0 true C)) ρ) C)
      (generalPred s names (extendAssignment U ρ) C) := by
  cases e:generalPolar 0 true C with
  | true=>
    apply generalVariance s names (extendAssignment (extremum true) ρ) (extendAssignment U ρ) 0 _ _ C true e
    · intro j hj; cases j with | zero=>contradiction | succ j=>rfl
    · intro v η
      change Derives B (runtimeTruth history p) [falsePred] (inst U v η)
      have ht : Derives B (runtimeTruth history p) [falsePred] truePred :=
        theoremIn (.arithmetic eqSymbol [.num 0,.num 0] true (fun _env=>(truthEq _ _ _ _).mpr rfl))
      exact _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND.contradiction ht (hyp List.mem_cons_self)
  | false=>
    have hh : generalPolar 0 false C=true := hb.resolve_left (by simp [e])
    apply generalVariance s names (extendAssignment U ρ) (extendAssignment (extremum false) ρ) 0 _ _ C false hh
    · intro j hj; cases j with | zero=>contradiction | succ j=>rfl
    · intro v η
      change Derives B (runtimeTruth history p) [inst U v η] truePred
      exact theoremIn (.arithmetic eqSymbol [.num 0,.num 0] true (fun _env=>(truthEq _ _ _ _).mpr rfl))

def dropLeftConj (A C : Formula) : Derives B truth [.conj A C] C :=
  andRight (hyp List.mem_cons_self)

/-- Soundness against every arithmetic structured witness, including
arbitrary ambient parameters and malformed shape. The only
restriction is actual one-variance at each binder of the declaration. -/
noncomputable def generalWitnessSound (history : PR 2) (p : PR 3) (s : RuntimeSymbols)
    (A : NamedTy) (ha : A.general) (hb : uniformlyBound A)
    (names ρ : Nat→Formula) (v : NTerm) (W : WitnessData) :
    Derives B (runtimeTruth history p) [structuredBad s A names ρ v W]
      (read (generalPred s names ρ A) v).neg := by
  induction A generalizing names ρ v W with
  | nat | var | named=>exact hyp List.mem_cons_self
  | arr A C _ ih=>
    by_cases hl : (NamedTy.arr A C).localType
    · rw [structuredBadLocal _ _ hl,generalPredLocal _ _ _ _ hl]
      exact hyp List.mem_cons_self
    · have h : localBool (.arr A C)=false := by
        cases hh:localBool (.arr A C) with
        | false=>rfl
        | true=>exact False.elim (hl ((localBoolExact _).mp hh))
      apply impliesTrans _ (rawArrSound s A C ha.1 names ρ v)
      unfold rawArrFailure
      cases W with
      | dummy | poly _ _ _=>
        simp only [structuredBad,h,Bool.false_eq_true,↓reduceIte]
        exact _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND.orLeft (hyp List.mem_cons_self)
      | arr Arg K W=>
        rw [structuredArr _ _ _ hl]
        apply mapDisjRight
        apply mapEx
        unfold arrFailureA
        apply mapEx
        unfold arrFailureK rawArrBodyK
        apply impliesTrans (dropLeftConj _ _)
        apply impliesTrans (dropLeftConj _ _)
        apply mapConjRight
        apply mapConjLeft
        apply goodToBad
        exact ih ha.2 hb.2 _ _ _ _
  | all C ih=>
    rw [rawPolyFailure]
    cases W with
    | dummy | arr _ _ _=>
      change Derives B (runtimeTruth history p) [.arith s.poly [v] false] _
      exact _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND.orLeft (hyp List.mem_cons_self)
    | poly U K W=>
      rw [structuredPoly]
      apply mapDisjRight
      apply mapEx
      unfold polyFailureBody
      apply impliesTrans (dropLeftConj _ _)
      apply mapConjLeft
      apply impliesTrans (goodToBad s C (shiftPred ∘ names) (extendAssignment (shiftPred U) (shiftPred ∘ ρ))
        (.var 0) W.shiftFamily (ih ha hb.2 _ _ _ _))
      exact goodContra s (generalExtremalLower history p s (shiftPred ∘ names) (shiftPred ∘ ρ)
        C hb.1 (shiftPred U)) (.var 0) NTerm.var

#print axioms generalWitnessSound
#print axioms generalWitnessComplete
#print axioms generalExtremalLower
end ParameterFreeReaders.Buchholz.ID.Candidates
