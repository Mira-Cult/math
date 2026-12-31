import ParameterFreeReadersCoding.GeneralUniformAliasBank
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
open PRSource (graphAtom)
theorem sliceParam (W : Formula) (tag : NTerm) (σ : Nat→NTerm) :
    paramSubst (slice W tag) σ=slice (paramSubst W σ) (tag.subst σ) := by
  unfold paramSubst slice
  simp only [Formula.subst,graphAtom,List.map_cons,List.map_nil,inst_subst,renameShiftSub]
  change Formula.ex (.conj
    (graphAtom pairIndexPR [((tag.subst σ).rename Nat.succ).rename Nat.succ,.var 1] (.var 0))
    (inst W (.var 0) (fun i=>(env 2 i).subst (liftN 2 σ))))=_
  rw [instEnvParam]
  rfl

/-- Recover the finite type-directed witness shape from the columns
of a single arbitrary unary arithmetic oracle. -/
def unpackWitness (A : NamedTy) (W : Formula) : WitnessData :=
  match A with
  | .nat | .var _ | .named _=>.dummy
  | .arr _a c=>if localBool A then .dummy else
    .arr (slice W (.num 0)) (slice W (.num 1))
      (unpackWitness c (slice (shiftPred (slice W (.num 2))) (.var 0)))
  | .all C=>.poly (slice W (.num 0)) (slice W (.num 1))
      (unpackWitness C (slice (shiftPred (slice W (.num 2))) (.var 0)))

theorem unpackWitnessSubst (A : NamedTy) (W : Formula) (σ : Nat→NTerm) :
    (unpackWitness A W).subst σ=unpackWitness A (paramSubst W σ) := by
  induction A generalizing W σ with
  | nat | var | named=>rfl
  | arr A C _ ih=>
    cases hb:localBool (.arr A C) <;>
      simp only [unpackWitness,hb,Bool.false_eq_true,↓reduceIte,WitnessData.subst,sliceParam,ih]
    rw [shiftPredUnder,sliceParam]
    rfl
  | all C ih=>
    simp only [unpackWitness,WitnessData.subst,ih,sliceParam]
    rw [shiftPredUnder,sliceParam]
    rfl

theorem unpackShiftFamily (A : NamedTy) (W : Formula) :
    (unpackWitness A (slice (shiftPred (slice W (.num 2))) (.var 0))).shiftFamily =
      unpackWitness A (slice (shiftPred (slice (shiftPred W) (.num 2))) (.var 0)) := by
  rw [WitnessData.shiftFamily,unpackWitnessSubst,sliceParam,shiftPredUnder,sliceParam]
  rfl

theorem unpackShiftSlice (W : Formula) (n : Nat) :
    shiftPred (slice W (.num n))=slice (shiftPred W) (.num n) := sliceParam _ _ _

/-- Exact formula-level equality, not merely semantic equivalence:
unpacking a single oracle's field columns into the type-shaped witness
produces the same original arithmetic bad-witness formula. -/
theorem unpackBadExact (s : RuntimeSymbols) (A : NamedTy) (names ρ : Nat→Formula)
    (v : NTerm) (W : Formula) :
    structuredBad s A names ρ v (unpackWitness A W)=badWitness s A names ρ v W := by
  induction A generalizing W names ρ v with
  | nat | var | named=>rfl
  | arr A C _ ih=>
    cases hb:localBool (.arr A C) with
    | true=>simp [structuredBad,badWitness,unpackWitness,hb]
    | false=>
      simp only [structuredBad,badWitness,unpackWitness,hb,Bool.false_eq_true,↓reduceIte]
      rw [unpackShiftFamily,unpackShiftFamily,ih]
      simp only [shiftTwicePred,unpackShiftSlice,fieldMember,shiftPredN]
  | all C ih=>
    simp only [structuredBad,badWitness,unpackWitness]
    rw [unpackShiftFamily,ih]
    simp only [shiftTwicePred,unpackShiftSlice,fieldMember,shiftPredN]

#print axioms sliceParam
#print axioms unpackWitnessSubst
#print axioms unpackBadExact
end ParameterFreeReaders.Buchholz.ID.Candidates
