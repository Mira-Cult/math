import ParameterFreeReadersCoding.OracleTemplateReplace
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge

theorem replShift (j : Nat) (F C : Formula) :
    replT j (shiftPred F) (shiftPred C)=shiftPred (replT j F C) :=
  replTParam _ _ _ _

theorem replAssignments (j : Nat) (F : Formula) (names : Nat→Formula) (n : Nat) :
    (fun i=>replT j (shiftPredN F n) (shiftAssignments names n i)) =
      shiftAssignments (fun i=>replT j F (names i)) n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    simp only [shiftPredN,shiftAssignments]
    funext i
    change replT j (shiftPred (shiftPredN F n)) (shiftPred (shiftAssignments names n i))=_
    rw [replShift,congrFun ih i]
    rfl

theorem replExtend (j : Nat) (F U : Formula) (ρ : Nat→Formula) :
    (fun i=>replT j F (extendAssignment U ρ i))=
      extendAssignment (replT j F U) (fun i=>replT j F (ρ i)) := by
  funext i; cases i <;> rfl

theorem replShiftN (j : Nat) (F W : Formula) (n : Nat) :
    replT j (shiftPredN F n) (shiftPredN W n)=shiftPredN (replT j F W) n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [shiftPredN,replShift,ih]

/-- A fixed template with one distinguished unary oracle symbol
instantiates exactly every arithmetic bad-witness formula. The
substitution is capture-safe through every logical/type binder. -/
theorem badWitnessReplace (s : RuntimeSymbols) (j : Nat) (hj : s.stepRow≠j) (A : NamedTy) (ha : A.general)
    (names ρ : Nat→Formula) (v : NTerm) (W F : Formula) :
    (badWitness s A names ρ v W).replace j F =
      badWitness s A (fun i=>replT j F (names i)) (fun i=>replT j F (ρ i)) v (replT j F W) := by
  induction A generalizing names ρ v W F with
  | nat | var | named=>
    simp only [badWitness,replaceNeg,replaceRead]
    rfl
  | arr A C _ ih=>
    by_cases hl : (NamedTy.arr A C).localType
    · rw [badWitnessLocal _ _ hl,badWitnessLocal _ _ hl,replaceNeg,replaceRead,localPredReplace _ _ hj _ _ _ _ hl]
    · have h : localBool (.arr A C)=false := by
        cases hh:localBool (.arr A C) with
        | false=>rfl
        | true=>exact False.elim (hl ((localBoolExact _).mp hh))
      simp only [badWitness,h,Bool.false_eq_true,↓reduceIte,Formula.replace,shiftPredRename,replaceNeg,
        callOKReplace _ _ hj,retOKReplace _ _ hj,fieldMember,replaceRead]
      rw [localPredReplace _ _ hj _ _ _ _ ha.1,ih ha.2]
      simp only [sliceReplace,replShift,shiftPredN,shiftAssignments,Function.comp_def]
  | all C ih=>
    simp only [badWitness,Formula.replace,shiftPredRename,replaceNeg,openOKReplace _ _ hj,retOKReplace _ _ hj,fieldMember,replaceRead]
    rw [ih ha]
    simp only [sliceReplace,replShift,replExtend,shiftAssignments,Function.comp_def]

theorem oracleRowRepl (j : Nat) (F : Formula) :
    replT j F (.row j (.var 0) true)=F := by
  unfold replT
  simp only [Formula.replace,↓reduceIte]
  change read (shiftPred F) (.var 0)=F
  rw [readShiftPred]
  -- Argument zero and untouched original parameters give identity.
  unfold inst
  have e : (fun | 0=>NTerm.var 0 | i+1=>.var (i+1))=NTerm.var := by funext n; cases n <;> rfl
  exact (congrArg (fun σ=>F.subst σ) e).trans (Formula.subst_var F)

theorem replLower (j : Nat) (F C : Formula) (h : C.lower j) :
    replT j F C=C := Formula.replaceLower _ _ _ h

/-- The original witness checker is one fixed finite NNF oracle
template. Earlier candidate row predicates remain literal, while the
single fresh oracle placeholder is replaceable by arbitrary unary
arithmetic formulas, with all numerical parameters preserved. -/
theorem badWitnessTemplate (s : RuntimeSymbols) (j : Nat) (hj : s.stepRow≠j)
    (A : NamedTy) (ha : A.general) (names ρ : Nat→Formula)
    (hn : ∀ i,(names i).lower j) (hr : ∀ i,(ρ i).lower j) (v : NTerm) (F : Formula) :
    (badWitness s A names ρ v (.row j (.var 0) true)).replace j F=
      badWitness s A names ρ v F := by
  rw [badWitnessReplace _ _ hj _ ha,oracleRowRepl]
  have eN : (fun i=>replT j F (names i))=names := by funext i; exact replLower _ _ _ (hn i)
  have eR : (fun i=>replT j F (ρ i))=ρ := by funext i; exact replLower _ _ _ (hr i)
  rw [eN,eR]

#print axioms badWitnessReplace
#print axioms badWitnessTemplate
end ParameterFreeReaders.Buchholz.ID.Candidates
