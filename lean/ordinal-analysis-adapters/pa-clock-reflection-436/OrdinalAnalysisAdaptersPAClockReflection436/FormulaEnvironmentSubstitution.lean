import OrdinalAnalysisAdaptersPAClockReflection436.MaskedContextSubstitution
import OrdinalAnalysisAdaptersPAClockReflection436.SourceWitnessSubstitution
import OrdinalAnalysisAdaptersPAClockReflection436.MaskedFormulaGoal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

theorem environmentVariableSubst (x y:PR k)(v:Fin k→M):
    eval (substTermCode x (mkVar y) (mkVar x)) v=eval (mkVar y) v:=by
  apply canonicalTermEq (substTermCodeValid _ _ _ _ (validVar _ _) (validVar _ _)) (validVar _ _)
  rw [substTermCodeRaw,rawVar,rawVar,varN,varN]
  change at2 termSubPR (pairN Z (eval x v)) (pairN (eval x v) (pairN Z (eval y v)))=pairN Z (eval y v)
  rw [subVar,ite_eq_left rfl]

theorem maskedEnvironmentSubstitution (o f n x y:PR k)(v:Fin k→M)
    (hx:eval x v≤ₚeval o v)(hfr:eval n v≤ₚeval x v):
    eval (mkSubst (maskedContext sourceFreeMask o (mkVar x) n f) x (mkVar y)) v=
      eval (maskedContext sourceFreeMask o (mkVar y) n f) v:=by
  apply canonicalFormulaEq (validSubst _ _ _ v (maskedContextValid _ _ _ _ _ v (validVar _ _)) (validVar _ _))
    (maskedContextValid _ _ _ _ _ v (validVar _ _))
  rw [rawSubst,maskedContext,maskedContext,twoE,twoE,maskParam,maskParam,pairE,pairE,pairE,pairE]
  have h:=maskedContextRawSubstitution sourceFreeMask (eval o v) (eval (mkVar x) v) (eval n v)
    (eval f v) (eval x v) (eval (mkVar y) v) (validVar _ _) (validVar _ _) hx hfr
  have he:eval (substTermCode (.proj 0) (.proj 1) (.proj 2))
      (push (eval x v) (push (eval (mkVar y) v) (push (eval (mkVar x) v) Fin.elim0)))=eval (mkVar y) v:=by
    apply canonicalTermEq (substTermCodeValid _ _ _ _ (by rw [Equations.proj];exact validVar _ _) (by rw [Equations.proj];exact validVar _ _)) (validVar _ _)
    rw [substTermCodeRaw,Equations.proj,Equations.proj,Equations.proj]
    change at2 termSubPR (Aperture.PRA.Packed.G (eval (mkVar x) v)) (pairN (eval x v) (Aperture.PRA.Packed.G (eval (mkVar y) v)))=_
    rw [←substTermCodeRaw,environmentVariableSubst]
  rw [he] at h
  exact h

theorem maskedEnvironmentSafe (o f n x y:PR k)(v:Fin k→M)
    (hy:eval y v≤ₚeval o v):
    at2 safePR (Aperture.PRA.Packed.G (eval (maskedContext sourceFreeMask o (mkVar x) n f) v))
      (pairN (eval x v) (Aperture.PRA.Packed.G (eval (mkVar y) v)))≠Z:=by
  rw [maskedContext,twoE,maskParam,pairE,pairE]
  exact maskedContextRawSubstitutionSafe _ _ _ _ _ _ _ (validVar _ _) (validVar _ _) (lowVar o y v hy).2

/-- The entire source clause is safely renamed from one fresh environment
variable to another. The original PA formula is unchanged literally;
only the source agreement and receipt graph's parameters change. -/
theorem maskedFormulaEnvironmentSubstitution (o f n x y:PR k)(v:Fin k→M)
    (hf:at1 formHeightPR (eval f v)≠Z)
    (hx:eval x v≤ₚeval o v)(hfr:eval n v≤ₚeval x v)
    (hfx:eval f v<ₚeval x v):
    eval (mkSubst (maskedFormulaGoal o f (mkVar x) n) x (mkVar y)) v=
      eval (maskedFormulaGoal o f (mkVar y) n) v:=by
  have hv:VForm (eval (canonF f) v):=by rw [canonFE];exact (canonFValid _).mpr hf
  have hctx:=maskedEnvironmentSubstitution o f n x y v hx hfr
  have hraw:=rawWitnessSubstitution true o f (mkVar x) x (mkVar y) v (validVar _ _) (validVar _ _) hx
  have hw:eval (rawWitnessCode true o f (substTermCode x (mkVar y) (mkVar x))) v=eval (rawWitnessCode true o f (mkVar y)) v:=by
    unfold rawWitnessCode
    rw [directTemplatePosEq _ _ _ _ (fun i=>Fin.cases (numeralAtValid _ _) (fun _=>substTermCodeValid _ _ _ _ (validVar _ _) (validVar _ _)) i),
      directTemplatePosEq _ _ _ _ (fun i=>Fin.cases (numeralAtValid _ _) (fun _=>validVar _ _) i)]
    apply templateFormCongr _ _ _ _ _
      (termPosEnvValid _ _ (fun i=>Fin.cases (numeralAtValid _ _) (fun _=>substTermCodeValid _ _ _ _ (validVar _ _) (validVar _ _)) i))
      (termPosEnvValid _ _ (fun i=>Fin.cases (numeralAtValid _ _) (fun _=>validVar _ _) i))
    intro i
    unfold termPosEnv
    split
    · rename_i hi
      exact Fin.cases rfl (fun _=>environmentVariableSubst x y v) (⟨i,hi⟩:Fin 2)
    · rfl
  rw [hw] at hraw
  apply canonicalFormulaEq
    (validSubst _ _ _ v (maskedFormulaGoalValid _ _ _ _ _ (validVar _ _) hv) (validVar _ _))
    (maskedFormulaGoalValid _ _ _ _ _ (validVar _ _) hv)
  have hc:=congrArg Aperture.PRA.Packed.G hctx
  have hr:=congrArg Aperture.PRA.Packed.G hraw
  rw [rawSubst] at hc hr
  unfold substN at hc hr
  unfold maskedFormulaGoal
  rw [rawSubst,rawImp,rawImp,rawImp,rawImp]
  unfold substN impN
  rw [subImp,subImp,hc,hr,canonFE,sndPair,formFresh _ _ _ hfx hf]

theorem maskedFormulaEnvironmentSafe (o f n x y:PR k)(v:Fin k→M)
    (hf:at1 formHeightPR (eval f v)≠Z)
    (hy:eval y v≤ₚeval o v)(hfy:eval f v<ₚeval y v):
    at2 safePR (Aperture.PRA.Packed.G (eval (maskedFormulaGoal o f (mkVar x) n) v))
      (pairN (eval x v) (Aperture.PRA.Packed.G (eval (mkVar y) v)))≠Z:=by
  unfold maskedFormulaGoal
  rw [rawImp];unfold impN;rw [safeImp,condNZ (maskedEnvironmentSafe o f n x y v hy),rawImp];unfold impN;rw [safeImp,canonFE,sndPair]
  have hs:=safeBounded (eval y v) (eval x v) (Aperture.PRA.Packed.G (eval (mkVar y) v))
    (fun j hj=>by rw [rawVar,varN];change at2 varPR (pairN Z (eval y v)) j=Z;rw [varVar,ite_eq_right (ltNe hj)]) _ hfy hf
  rw [hs,condNZ (show (O:M)≠Z from Equations.nz _)]
  exact rawWitnessSubstitutionSafe _ _ _ _ _ _ _ (validVar _ _) (lowVar o y v hy)

/-- Actual original proof-code instantiation, not a semantic renaming:
generalize on the old fresh environment variable, then eliminate the
quantifier with the new one, checking both capture guards and exact
original canonical source formula. -/
def renameEnvironmentProof (o f n x y c:PR k):PR k:=
  let p:=maskedFormulaGoal o f (mkVar x) n
  instTermProof x p (genProof x p c) (mkVar y)
theorem renameEnvironmentProofValid (o f n x y c:PR k)(v:Fin k→M)
    (hf:at1 formHeightPR (eval f v)≠Z)
    (hx:eval x v≤ₚeval o v)(hy:eval y v≤ₚeval o v)
    (hfr:eval n v≤ₚeval x v)(hfx:eval f v<ₚeval x v)(hfy:eval f v<ₚeval y v)
    (hc:VProof (eval c v) (eval (maskedFormulaGoal o f (mkVar x) n) v)):
    VProof (eval (renameEnvironmentProof o f n x y c) v) (eval (maskedFormulaGoal o f (mkVar y) n) v):=by
  have hv:VForm (eval (canonF f) v):=by rw [canonFE];exact (canonFValid _).mpr hf
  have h:=instTermValid x (maskedFormulaGoal o f (mkVar x) n) _ (mkVar y) v
    (maskedFormulaGoalValid _ _ _ _ _ (validVar _ _) hv) (validVar _ _)
    (genProofValid _ _ _ _ hc) (maskedFormulaEnvironmentSafe o f n x y v hf hy hfy)
  unfold instTermForm at h
  rw [maskedFormulaEnvironmentSubstitution o f n x y v hf hx hfr hfx] at h
  exact h
#print axioms renameEnvironmentProofValid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
