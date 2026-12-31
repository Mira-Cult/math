import ParameterFreeReadersCoding.GeneralCandidateVariance
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp andIntro andLeft andRight existsIntro existsElim imp weaken)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def pullConjEx (P F : Formula) :
    Derives B truth [.conj P (.ex F)] (.ex (.conj (P.rename Nat.succ) F)) := by
  have h : Derives B truth [.conj P (.ex F)] (.conj P (.ex F)) := hyp List.mem_cons_self
  apply existsElim (andRight h)
  change Derives B truth [F,.conj (P.rename Nat.succ) (.ex (F.rename (renLift Nat.succ)))]
    (.ex ((Formula.conj (P.rename Nat.succ) F).rename (renLift Nat.succ)))
  apply existsIntro (.var 0)
  rw [liftRenameAt]
  exact andIntro (andLeft (hyp (List.mem_cons_of_mem _ List.mem_cons_self))) (hyp List.mem_cons_self)

def pushConjEx (P F : Formula) :
    Derives B truth [.ex (.conj (P.rename Nat.succ) F)] (.conj P (.ex F)) := by
  apply existsElim (hyp List.mem_cons_self : Derives B truth [.ex (.conj (P.rename Nat.succ) F)] (.ex (.conj (P.rename Nat.succ) F)))
  let Γ : Sequent := .conj (P.rename Nat.succ) F::[.ex ((Formula.conj (P.rename Nat.succ) F).rename (renLift Nat.succ))]
  change Derives B truth Γ (.conj (P.rename Nat.succ) (.ex (F.rename (renLift Nat.succ))))
  have h : Derives B truth Γ (.conj (P.rename Nat.succ) F) := hyp List.mem_cons_self
  apply andIntro (andLeft h)
  apply existsIntro (.var 0)
  rw [liftRenameAt]
  exact andRight h

def canonicalWitness : NamedTy→WitnessData
  | .nat | .var _ | .named _=>.dummy
  | .arr A C=>if localBool (.arr A C) then .dummy else .arr truePred truePred (canonicalWitness C)
  | .all C=>.poly (extremum (generalPolar 0 true C)) truePred (canonicalWitness C)

theorem canonicalWitnessSubst (A : NamedTy) (σ : Nat→NTerm) :
    (canonicalWitness A).subst σ=canonicalWitness A := by
  induction A generalizing σ with
  | nat | var | named=>rfl
  | arr A C _ ih=>
    unfold canonicalWitness
    split
    · rfl
    · simp only [WitnessData.subst,ih]
      rfl
  | all C ih=>simp only [canonicalWitness,WitnessData.subst,ih,extremumFixed]; rfl

theorem canonicalWitnessFamily (A : NamedTy) : (canonicalWitness A).shiftFamily=canonicalWitness A :=
  canonicalWitnessSubst _ _

theorem generalShift (s : RuntimeSymbols) (names ρ : Nat→Formula) (A : NamedTy) :
    shiftPred (generalPred s names ρ A)=generalPred s (shiftPred ∘ names) (shiftPred ∘ ρ) A :=
  generalPredParam _ _ _ _ _

theorem readGeneralGood (s : RuntimeSymbols) (A : NamedTy)
    (names ρ : Nat→Formula) (k : NTerm) :
    read (good s (generalPred s names ρ A)) k=
      .all (.disj (read (generalPred s (shiftPred ∘ names) (shiftPred ∘ ρ) A) (.var 0)).neg
        (retOK s (.var 0) (k.rename Nat.succ))) := by
  unfold read
  rw [instGood,←generalShift]
  change Formula.all (.disj (inst (generalPred s names ρ A) (.var 0) (shiftAssignment NTerm.var)).neg
      (retOK s (.var 0) (k.rename Nat.succ)))=_
  rw [show inst (shiftPred (generalPred s names ρ A)) (.var 0) NTerm.var=
    inst (generalPred s names ρ A) (.var 0) (shiftAssignment NTerm.var) from readShiftPred _ _]

/-- Common un-witnessed negative body of a nonlocal arrow, with
argument and stack both numerically exposed. -/
def rawArrBodyK (s : RuntimeSymbols) (A C : NamedTy) (names ρ : Nat→Formula) (v a : NTerm) : Formula :=
  .conj (read (localPred s (shiftPred ∘ names) (shiftPred ∘ ρ) A) (a.rename Nat.succ))
    (.conj (read (good s (generalPred s (shiftPred ∘ names) (shiftPred ∘ ρ) C)) (.var 0))
      (callOK s (v.rename Nat.succ) (a.rename Nat.succ) (.var 0)).neg)

def rawArrFailure (s : RuntimeSymbols) (A C : NamedTy) (names ρ : Nat→Formula) (v : NTerm) : Formula :=
  .disj (.arith s.lambda [v] false)
    (.ex (.ex (rawArrBodyK s A C (shiftPred ∘ names) (shiftPred ∘ ρ) (v.rename Nat.succ) (.var 0))))

/-- Exact normalized negative arrow formula; the only logical
commutation is existential distribution past a fresh conjunct. -/
def rawArrComplete (s : RuntimeSymbols) (A C : NamedTy) (ha : A.localType)
    (names ρ : Nat→Formula) (v : NTerm) :
    Derives B truth [(read (generalPred s names ρ (.arr A C)) v).neg]
      (rawArrFailure s A C names ρ v) := by
  unfold generalPred read
  rw [instArrow,generalPredLocal _ _ _ _ ha]
  simp only [Formula.neg,imp,Formula.neg_neg]
  unfold rawArrFailure rawArrBodyK
  apply mapDisjRight
  apply mapEx
  unfold callComp
  simp only [Formula.neg,imp,Formula.neg_neg]
  have d := pullConjEx (B:=B) (truth:=truth)
    (inst (localPred s names ρ A) (.var 0) (shiftAssignment NTerm.var))
    (.conj (inst (good s (generalPred s names ρ C)) (.var 0) (shiftAssignment (shiftAssignment NTerm.var)))
      (callOK s ((v.rename Nat.succ).rename Nat.succ) (.var 1) (.var 0)).neg)
  have er : (inst (localPred s names ρ A) (.var 0) (shiftAssignment NTerm.var)).rename Nat.succ=
      inst (localPred s names ρ A) (.var 1) (shiftAssignment (shiftAssignment NTerm.var)) := by
    rw [Formula.rename_as_subst,inst_subst]
    rfl
  change Derives B truth [_] (.ex (.conj ((inst (localPred s names ρ A) (.var 0) (shiftAssignment NTerm.var)).rename Nat.succ) _)) at d
  rw [er] at d
  -- explicit two shifts for both domain and continuation candidates
  have eA : inst (localPred s names ρ A) (.var 1) (shiftAssignment (shiftAssignment NTerm.var)) =
      inst (localPred s (shiftPred ∘ (shiftPred ∘ names)) (shiftPred ∘ (shiftPred ∘ ρ)) A) (.var 1) NTerm.var := by
    rw [←shiftLocal _ _ _ _ ha,←shiftLocal _ _ _ _ ha]
    unfold shiftPred
    rw [inst_param,inst_param]
    rfl
  have eC : inst (good s (generalPred s names ρ C)) (.var 0) (shiftAssignment (shiftAssignment NTerm.var)) =
      inst (good s (generalPred s (shiftPred ∘ (shiftPred ∘ names)) (shiftPred ∘ (shiftPred ∘ ρ)) C)) (.var 0) NTerm.var := by
    rw [←generalShift,←generalShift]
    unfold shiftPred
    rw [←good_param,←good_param]
    rw [inst_param,inst_param]
    rfl
  -- goal and proof now differ only by the unfolded read notation.
  rw [eC]
  rw [eA,eC] at d
  exact d

def rawArrSound (s : RuntimeSymbols) (A C : NamedTy) (ha : A.localType)
    (names ρ : Nat→Formula) (v : NTerm) :
    Derives B truth [rawArrFailure s A C names ρ v]
      (read (generalPred s names ρ (.arr A C)) v).neg := by
  unfold generalPred read
  rw [instArrow,generalPredLocal _ _ _ _ ha]
  simp only [Formula.neg,imp,Formula.neg_neg]
  unfold rawArrFailure rawArrBodyK
  apply mapDisjRight
  apply mapEx
  unfold callComp
  simp only [Formula.neg,imp,Formula.neg_neg]
  have d := pushConjEx (B:=B) (truth:=truth)
    (inst (localPred s names ρ A) (.var 0) (shiftAssignment NTerm.var))
    (.conj (inst (good s (generalPred s names ρ C)) (.var 0) (shiftAssignment (shiftAssignment NTerm.var)))
      (callOK s ((v.rename Nat.succ).rename Nat.succ) (.var 1) (.var 0)).neg)
  have er : (inst (localPred s names ρ A) (.var 0) (shiftAssignment NTerm.var)).rename Nat.succ=
      inst (localPred s names ρ A) (.var 1) (shiftAssignment (shiftAssignment NTerm.var)) := by
    rw [Formula.rename_as_subst,inst_subst]
    rfl
  change Derives B truth [.ex (.conj ((inst (localPred s names ρ A) (.var 0) (shiftAssignment NTerm.var)).rename Nat.succ) _)] _ at d
  rw [er] at d
  -- explicit two shifts for both domain and continuation candidates
  have eA : inst (localPred s names ρ A) (.var 1) (shiftAssignment (shiftAssignment NTerm.var)) =
      inst (localPred s (shiftPred ∘ (shiftPred ∘ names)) (shiftPred ∘ (shiftPred ∘ ρ)) A) (.var 1) NTerm.var := by
    rw [←shiftLocal _ _ _ _ ha,←shiftLocal _ _ _ _ ha]
    unfold shiftPred
    rw [inst_param,inst_param]
    rfl
  have eC : inst (good s (generalPred s names ρ C)) (.var 0) (shiftAssignment (shiftAssignment NTerm.var)) =
      inst (good s (generalPred s (shiftPred ∘ (shiftPred ∘ names)) (shiftPred ∘ (shiftPred ∘ ρ)) C)) (.var 0) NTerm.var := by
    rw [←generalShift,←generalShift]
    unfold shiftPred
    rw [←good_param,←good_param]
    rw [inst_param,inst_param]
    rfl
  -- goal and proof now differ only by the unfolded read notation.
  rw [eC]
  rw [eA,eC] at d
  exact d

/-- The negative polymorphic formula at a fixed numerical witness
stack, with arbitrary ambient template parameters. -/
theorem rawPolyFailure (s : RuntimeSymbols) (C : NamedTy) (names ρ : Nat→Formula) (v : NTerm) :
    (read (generalPred s names ρ (.all C)) v).neg=
      .disj (.arith s.poly [v] false) (.ex
        (.conj (read (good s (generalPred s (shiftPred ∘ names)
          (extendAssignment (extremum (generalPolar 0 true C)) (shiftPred ∘ ρ)) C)) (.var 0))
          (openOK s (v.rename Nat.succ) (.var 0)).neg)) := by
  change (inst (polyPred s (generalPred s names (extendAssignment (extremum (generalPolar 0 true C)) ρ) C)) v NTerm.var).neg=_
  rw [instPoly]
  simp only [Formula.neg,Formula.neg_neg]
  have e : shiftPred ∘ extendAssignment (extremum (generalPolar 0 true C)) ρ =
      extendAssignment (extremum (generalPolar 0 true C)) (shiftPred ∘ ρ) := by
    rw [shiftExtend]
    congr 1
    exact extremumFixed _ _
  rw [←e,←generalShift]
  have h : good s (shiftPred (generalPred s names (extendAssignment (extremum (generalPolar 0 true C)) ρ) C)) =
      shiftPred (good s (generalPred s names (extendAssignment (extremum (generalPolar 0 true C)) ρ) C)) := by
    unfold shiftPred; rw [good_param]
  rw [h]
  rw [readShiftPred]
  rfl

#print axioms rawArrSound
#print axioms rawPolyFailure
#print axioms pullConjEx
#print axioms rawArrComplete
end ParameterFreeReaders.Buchholz.ID.Candidates
