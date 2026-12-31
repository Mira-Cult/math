import ParameterFreeReadersCoding.WitnessOracleCongruence
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
open PRSource (graphAtom)

/-- Oracle substitution under a unary candidate's principal slot. -/
def replT (j : Nat) (F C : Formula) : Formula := C.replace j (shiftPred F)

theorem shiftPredRename (F : Formula) : F.rename (renLift Nat.succ)=shiftPred F := by
  rw [Formula.rename_as_subst]
  unfold shiftPred paramSubst
  congr 1
  funext i; cases i <;> rfl

theorem replaceAll (j : Nat) (F C : Formula) :
    (Formula.all C).replace j F=.all (C.replace j (shiftPred F)) := by
  rw [Formula.replace,shiftPredRename]

theorem replaceEx (j : Nat) (F C : Formula) :
    (Formula.ex C).replace j F=.ex (C.replace j (shiftPred F)) := by
  rw [Formula.replace,shiftPredRename]

theorem replaceInst (j : Nat) (F C : Formula) (v : NTerm) (ρ : Nat→NTerm) :
    inst (replT j F C) v ρ=(inst C v ρ).replace j (paramSubst F ρ) := by
  unfold inst replT
  rw [Formula.replaceSubst]
  congr 1
  unfold shiftPred paramSubst
  rw [Formula.subst_comp]
  congr 1
  funext i
  cases i with
  | zero=>rfl
  | succ i=>rfl

theorem replaceRead (j : Nat) (F C : Formula) (v : NTerm) :
    (read C v).replace j F=read (replT j F C) v := by
  unfold read
  rw [replaceInst]
  have h : paramSubst F NTerm.var=F := by
    unfold paramSubst
    have e : subLift NTerm.var=NTerm.var := by funext i; cases i <;> rfl
    rw [e,Formula.subst_var]
  rw [h]

theorem replTParam (j : Nat) (F C : Formula) (σ : Nat→NTerm) :
    replT j (paramSubst F σ) (paramSubst C σ)=paramSubst (replT j F C) σ := by
  unfold replT paramSubst
  rw [Formula.replaceSubst]
  congr 1
  exact (shiftPredUnder F σ).symm

theorem shiftParamEnv (F : Formula) :
    paramSubst F (env 2)=shiftPred (shiftPred F) := by
  unfold shiftPred
  rw [paramSubstComp]
  congr 1
  funext i
  change NTerm.var (2+i)=.var (i+1+1)
  congr 1 <;> omega

theorem shiftParamEnv3 (F : Formula) :
    paramSubst F (env 3)=shiftPred (shiftPred (shiftPred F)) := by
  unfold shiftPred
  rw [paramSubstComp,paramSubstComp]
  congr 1
  funext i
  change NTerm.var (3+i)=.var (i+1+1+1)
  congr 1 <;> omega

theorem retOKReplace (s : RuntimeSymbols) (j : Nat) (h : s.stepRow≠j) (F : Formula) (v k : NTerm) :
    (retOK s v k).replace j F=retOK s v k := by
  simp [retOK,Formula.replace,h]

theorem callOKReplace (s : RuntimeSymbols) (j : Nat) (h : s.stepRow≠j) (F : Formula) (v a k : NTerm) :
    (callOK s v a k).replace j F=callOK s v a k := by
  simp [callOK,Formula.replace,h]

theorem openOKReplace (s : RuntimeSymbols) (j : Nat) (h : s.stepRow≠j) (F : Formula) (v k : NTerm) :
    (openOK s v k).replace j F=openOK s v k := by
  simp [openOK,Formula.replace,h]

theorem replaceNeg (A F : Formula) (j : Nat) :
    A.neg.replace j F=(A.replace j F).neg := by
  induction A generalizing F with
  | arith=>rfl
  | row i t b=>by_cases e : i=j <;> cases b <;> simp [Formula.neg,Formula.replace,e,Formula.neg_neg]
  | conj A C ihA ihC | disj A C ihA ihC=>simp [Formula.replace,Formula.neg,ihA,ihC]
  | all C ih | ex C ih=>simp [Formula.replace,Formula.neg,ih]

theorem goodReplace (s : RuntimeSymbols) (j : Nat) (h : s.stepRow≠j) (F C : Formula) :
    replT j F (good s C)=good s (replT j F C) := by
  unfold replT good
  rw [replaceAll]
  simp only [Formula.replace,replaceNeg,retOKReplace _ _ h]
  change Formula.all (.disj ((inst C (.var 0) (env 2)).replace j (shiftPred (shiftPred F))).neg
    (retOK s (.var 0) (.var 1)))=_
  rw [←shiftParamEnv,←replaceInst]
  rfl

theorem arrowReplace (s : RuntimeSymbols) (j : Nat) (h : s.stepRow≠j) (F A C : Formula) :
    replT j F (arrow s A C)=arrow s (replT j F A) (replT j F C) := by
  change ((arrow s A C).replace j (shiftPred F))=_
  unfold arrow
  simp only [Formula.replace,replaceNeg,shiftPredRename,callOKReplace _ _ h]
  have e2:=shiftParamEnv F
  have e3:=shiftParamEnv3 F
  rw [←e3,←e2,←replaceInst,←replaceInst,goodReplace _ _ h]

theorem sliceReplace (j : Nat) (F W : Formula) (tag : NTerm) :
    replT j F (slice W tag)=slice (replT j F W) tag := by
  unfold replT slice
  rw [replaceEx]
  simp only [Formula.replace,graphAtom]
  rw [←shiftParamEnv,←replaceInst]
  rfl

theorem localPredReplace (s : RuntimeSymbols) (j : Nat) (h : s.stepRow≠j) (F : Formula)
    (names ρ : Nat→Formula) (A : NamedTy) (ha : A.localType) :
    replT j F (localPred s names ρ A)=
      localPred s (fun i=>replT j F (names i)) (fun i=>replT j F (ρ i)) A := by
  induction A with
  | nat | var | named=>rfl
  | arr A C ia ic=>simp only [localPred,arrowReplace _ _ h,ia ha.1,ic ha.2]
  | all C=>exact False.elim ha

#print axioms arrowReplace
#print axioms sliceReplace
end ParameterFreeReaders.Buchholz.ID.Candidates
