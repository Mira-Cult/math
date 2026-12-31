import ParameterFreeReadersCoding.LocalAliasWitness
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp andIntro andLeft andRight orRight orLeft orElim weaken)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- Positive logical-context mapping on literal, finite derivations. -/
def mapConjRight (P A C : Formula) (d : Derives B truth [A] C) :
    Derives B truth [.conj P A] (.conj P C) := by
  have h : Derives B truth [.conj P A] (.conj P A) := hyp List.mem_cons_self
  exact andIntro (andLeft h) (useSequent [A] d (fun a ha=>by
    have e:=List.mem_singleton.mp ha; subst a; exact andRight h))

def mapDisjRight (P A C : Formula) (d : Derives B truth [A] C) :
    Derives B truth [.disj P A] (.disj P C) := by
  apply orElim (hyp List.mem_cons_self : Derives B truth [.disj P A] (.disj P A))
  · exact orLeft (hyp List.mem_cons_self)
  · exact orRight (weaken (by intro a ha; have e:=List.mem_singleton.mp ha; subst a; exact List.mem_cons_self) d)

def mapDisjLeft (P A C : Formula) (d : Derives B truth [A] C) :
    Derives B truth [.disj A P] (.disj C P) := by
  apply orElim (hyp List.mem_cons_self : Derives B truth [.disj A P] (.disj A P))
  · exact orLeft (weaken (by intro a ha; have e:=List.mem_singleton.mp ha; subst a; exact List.mem_cons_self) d)
  · exact orRight (hyp List.mem_cons_self)

def mapConjLeft (P A C : Formula) (d : Derives B truth [A] C) :
    Derives B truth [.conj A P] (.conj C P) := by
  have h : Derives B truth [.conj A P] (.conj A P) := hyp List.mem_cons_self
  exact andIntro (useSequent [A] d (fun a ha=>by
    have e:=List.mem_singleton.mp ha; subst a; exact andLeft h)) (andRight h)

theorem liftRenameAt (A : Formula) : (A.rename (renLift Nat.succ)).at (.var 0)=A := by
  rw [Formula.at,Formula.rename_as_subst,Formula.subst_comp]
  have h : (fun n=>(NTerm.var (renLift Nat.succ n)).subst (argSub (.var 0)))=NTerm.var := by
    funext n; cases n <;> rfl
  change A.subst (fun n=>(NTerm.var (renLift Nat.succ n)).subst (argSub (.var 0)))=A
  rw [h,Formula.subst_var]

def mapAll (A C : Formula) (d : Derives B truth [A] C) :
    Derives B truth [.all A] (.all C) := by
  change StandardProof B truth [.all C,.ex A.neg]
  apply StandardProof.all
  change StandardProof B truth [C,.ex (A.neg.rename (renLift Nat.succ))]
  let D:=A.neg.rename (renLift Nat.succ)
  apply StandardProof.weaken (Γ:=[.ex D,C]) (by intro f hf; simp only [List.mem_cons,List.not_mem_nil,or_false] at hf ⊢; exact hf.symm)
  apply StandardProof.ex [C] D (.var 0)
  rw [liftRenameAt]
  change StandardProof B truth [C,A.neg] at d
  exact StandardProof.weaken (by intro f hf; simp only [List.mem_cons,List.not_mem_nil,or_false] at hf ⊢; exact hf.symm) d

def mapEx (A C : Formula) (d : Derives B truth [A] C) :
    Derives B truth [.ex A] (.ex C) := by
  change StandardProof B truth [.ex C,.all A.neg]
  apply StandardProof.weaken (Γ:=[.all A.neg,.ex C]) (by intro f hf; simp only [List.mem_cons,List.not_mem_nil,or_false] at hf ⊢; exact hf.symm)
  apply StandardProof.all
  change StandardProof B truth [A.neg,.ex (C.rename (renLift Nat.succ))]
  let D:=C.rename (renLift Nat.succ)
  apply StandardProof.weaken (Γ:=[.ex D,A.neg]) (by intro f hf; simp only [List.mem_cons,List.not_mem_nil,or_false] at hf ⊢; exact hf.symm)
  apply StandardProof.ex [A.neg] D (.var 0)
  rw [liftRenameAt]
  exact d

/-- The canonical finite witness tree shape depends only on the type,
not on the supplied witness predicates. Missing fields are arbitrary
true formulas; the original invalid-shape branch remains admissible. -/
def normalizeWitness (A : NamedTy) (W : WitnessData) : WitnessData :=
  match A with
  | .nat | .var _ | .named _ => .dummy
  | .arr _ C =>
    if localBool A then .dummy else
      match W with
      | .arr a k U=>.arr a k (normalizeWitness C U)
      | _=>.arr truePred truePred (normalizeWitness C .dummy)
  | .all C=>
    match W with
    | .poly a k U=>.poly a k (normalizeWitness C U)
    | _=>.poly truePred truePred (normalizeWitness C .dummy)

theorem normalizeWitnessSubst (A : NamedTy) (W : WitnessData) (σ : Nat→NTerm) :
    (normalizeWitness A W).subst σ=normalizeWitness A (W.subst σ) := by
  induction A generalizing W σ with
  | nat | var | named=>rfl
  | arr A C _ ih=>cases W <;> cases h : localBool (.arr A C) <;> simp [normalizeWitness,h,WitnessData.subst,ih,truePred,paramSubst,Formula.subst,NTerm.subst]
  | all C ih=>cases W <;> simp [normalizeWitness,WitnessData.subst,ih,truePred,paramSubst,Formula.subst,NTerm.subst]

theorem normalizeWitnessShiftFamily (A : NamedTy) (W : WitnessData) :
    (normalizeWitness A W).shiftFamily=normalizeWitness A W.shiftFamily :=
  normalizeWitnessSubst _ _ _

/-- Every supplied malformed or differently shaped witness can be
widened to the unique type-directed finite shape. Actual object
derivation, with arbitrary earlier row literals in the formulas. -/
noncomputable def badShapeNormalize (s : RuntimeSymbols) (A : NamedTy) (names ρ : Nat→Formula)
    (v : NTerm) (W : WitnessData) :
    Derives B truth [structuredBad s A names ρ v W]
      (structuredBad s A names ρ v (normalizeWitness A W)) := by
  induction A generalizing names ρ v W with
  | nat | var | named=>exact hyp List.mem_cons_self
  | arr A C _ ih=>
    by_cases hl : (NamedTy.arr A C).localType
    · rw [structuredBadLocal _ _ hl,structuredBadLocal _ _ hl]
      exact hyp List.mem_cons_self
    · have h : localBool (.arr A C)=false := by
        cases hb:localBool (.arr A C) with
        | false=>rfl
        | true=>exact False.elim (hl ((localBoolExact _).mp hb))
      cases W with
      | dummy | poly _ _ _=>
        simp only [normalizeWitness,h,Bool.false_eq_true,↓reduceIte]
        rw [structuredArr _ _ _ hl]
        simp only [structuredBad,h,Bool.false_eq_true,↓reduceIte]
        exact orLeft (hyp List.mem_cons_self)
      | arr Arg K W=>
        simp only [normalizeWitness,h,Bool.false_eq_true,↓reduceIte]
        rw [structuredArr _ _ _ hl,structuredArr _ _ _ hl]
        apply mapDisjRight
        apply mapEx
        unfold arrFailureA
        apply mapEx
        unfold arrFailureK
        apply mapConjRight
        apply mapConjRight
        apply mapConjRight
        apply mapConjLeft
        unfold structuredGood
        apply mapAll
        apply mapDisjLeft
        rw [normalizeWitnessShiftFamily,normalizeWitnessShiftFamily]
        exact ih _ _ _ _
  | all C ih=>
    cases W with
    | dummy | arr _ _ _=>
      simp only [normalizeWitness]
      rw [structuredPoly]
      change Derives B truth [.arith s.poly [v] false] _
      exact orLeft (hyp List.mem_cons_self)
    | poly U K W=>
      simp only [normalizeWitness]
      rw [structuredPoly,structuredPoly]
      apply mapDisjRight
      apply mapEx
      unfold polyFailureBody
      apply mapConjRight
      apply mapConjLeft
      unfold structuredGood
      apply mapAll
      apply mapDisjLeft
      rw [normalizeWitnessShiftFamily]
      exact ih _ _ _ _

#print axioms badShapeNormalize
#print axioms mapAll
#print axioms mapEx
#print axioms normalizeWitnessSubst
end ParameterFreeReaders.Buchholz.ID.Candidates
