import OrdinalAnalysisAdaptersPAClockReflection436.DirectQuantifierProof
import OrdinalAnalysisAdaptersPAModel436.PAAlphaGuarded
import OrdinalAnalysisAdaptersPASchematic436.TemplateFreeAbsence
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open L2Logic.DirectGraph
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

/-- The outer canonical name cannot be captured by any interior binder.
Only the literal variable term is needed, not an arbitrary high term. -/
theorem schemaNormSafeHighVar (a o x y:M)(p:PALogic.Spec.PA.Form)(E:Nat→M)
    (hy:o⊕ₚschemaSize a (L2Logic.L2.ofPA p)<ₚy):
    at2 safePR (schemaNormEnv a o (L2Logic.L2.ofPA p) E) (pairN x (pairN Z y))=S Z:=by
  induction p generalizing E with
  | eq t u=>rw [L2Logic.L2.ofPA,schemaNormEnv,safeAtom 0 _ _ _ (Or.inl rfl)]
  | lt t u=>rw [L2Logic.L2.ofPA,schemaNormEnv,safeAtom 1 _ _ _ (Or.inr rfl)]
  | imp p q ih jh=>
    have hp:o⊕ₚschemaSize a (L2Logic.L2.ofPA p)<ₚy:=ltOfLELT (leAddLeft o (leTrans (leParts _ _) (leStep _))) hy
    have hq:o⊕ₚschemaSize a (L2Logic.L2.ofPA q)<ₚy:=ltOfLELT (leAddLeft o (leTrans (leParts' _ _) (leStep _))) hy
    rw [L2Logic.L2.ofPA,schemaNormEnv,safeImp,ih _ hp,jh _ hq,condS]
  | neg p ih=>
    have hp:o⊕ₚschemaSize a (L2Logic.L2.ofPA p)<ₚy:=ltOfLELT (leAddLeft o (leStep _)) hy
    rw [L2Logic.L2.ofPA,schemaNormEnv,safeNeg,ih _ hp]
  | all b p ih=>
    have hp:o⊕ₚschemaSize a (L2Logic.L2.ofPA p)<ₚy:=ltOfLELT (leAddLeft o (leStep _)) hy
    rw [L2Logic.L2.ofPA,schemaNormEnv,safeAll]
    split
    · rfl
    · have hm:o⊕ₚS (schemaSize a (L2Logic.L2.ofPA p))≠y:=ltNe hy
      rw [varVar,ite_eq_right hm,condZ,condS,ih _ hp]

theorem directTemplateSafeHighVar {n:Nat}(r:GraphMacro n)(o x y:PR k)(xs:Fin n→PR k)(v:Fin k→M)
    (hxs:∀i,VTerm (eval (xs i) v))
    (hy:eval o v⊕ₚeval (sizeCode r :PR k) v<ₚeval y v):
    at2 safePR (Aperture.PRA.Packed.G (eval (template o r xs) v)) (pairN (eval x v) (Aperture.PRA.Packed.G (eval (mkVar y) v)))≠Z:=by
  rw [directTemplatePosEq _ _ _ _ hxs,templateFormRaw (Z:M),rawVar,varN]
  change at2 safePR _ (pairN (eval x v) (pairN Z (eval y v)))≠Z
  have h:=schemaNormSafeHighVar (Z:M) (eval o v) (eval x v) (eval y v) (positionalBody r)
      (fun i=>Aperture.PRA.Packed.G (eval (termPosEnv xs i) v)) (by unfold positionalBody;rw [eraseExact,←sizeCodeExact r _ (Z:M)];exact hy)
  rw [h];exact Equations.nz _

theorem directTemplateAbsent {n:Nat}(r:GraphMacro n)(o:PR k)(xs:Fin n→PR k)(v:Fin k→M)(z:M)
    (hxs:∀i,VTerm (eval (xs i) v))(hz:∀i,at2 varPR (Aperture.PRA.Packed.G (eval (xs i) v)) z=Z):
    at2 freePR (Aperture.PRA.Packed.G (eval (template o r xs) v)) z=Z:=by
  rw [directTemplatePosEq _ _ _ _ hxs]
  apply templateFormAbsent
  intro i
  unfold termPosEnv
  split
  · exact hz _
  · rw [rawZero,varZero]

def directBinderRename {n:Nat}(r:GraphMacro (n+1))(o x y:PR k)(xs:Fin n→PR k):PR k :=
  alphaBackwardProof x y (template o r (Fin.cases (mkVar x) xs))

theorem directBinderRenameValid {n:Nat}(r:GraphMacro (n+1))(o x y:PR k)(xs:Fin n→PR k)(v:Fin k→M)
    (hxs:∀i,LowTerm o (xs i) v)
    (hy:eval y v≤ₚeval o v)
    (hfree:∀i,at2 varPR (Aperture.PRA.Packed.G (eval (xs i) v)) (eval y v)=Z)
    (hx:eval o v⊕ₚeval (sizeCode r :PR k) v<ₚeval x v):
    VProof (eval (directBinderRename r o x y xs) v)
      (eval (mkImp (mkAll y (template o r (Fin.cases (mkVar y) xs)))
        (mkAll x (template o r (Fin.cases (mkVar x) xs)))) v):=by
  let p:=template o r (Fin.cases (mkVar x) xs)
  have hargs:∀i,VTerm (eval (Fin.cases (mkVar x) xs i) v):=fun i=>Fin.cases (validVar _ _) (fun j=>(hxs j).1) i
  have hP:=templateValid r o _ v hargs
  have hne:eval x v≠eval y v:=(ltNe (ltOfLELT (leTrans hy (leParts _ _)) hx)).symm
  have hf:at2 freePR (Aperture.PRA.Packed.G (eval p v)) (eval y v)=Z:=by
    apply directTemplateAbsent _ _ _ _ _ hargs
    intro i
    refine Fin.cases ?_ (fun j=>hfree j) i
    rw [Fin.cases_zero,rawVar,varN]
    change at2 varPR (pairN Z (eval x v)) (eval y v)=Z
    rw [varVar,ite_eq_right hne.symm]
  have hs:=directTemplateSafeLow r o x (mkVar y) _ v hargs (lowVar _ _ _ hy)
  have hhs:=directTemplateSafeHighVar r o y x _ v hargs hx
  have eq:=directChildSubstitution r o x (mkVar y) xs v (validVar _ _) hxs hx
  have h:= (alphaGuardedBoth x y p v hP hf hs hne hhs).2
  have allEq:eval (mkAll y (mkSubst p x (mkVar y))) v=eval (mkAll y (template o r (Fin.cases (mkVar y) xs))) v:=by
    apply canonicalFormulaEq (validAll _ _ _ (validSubst _ _ _ v hP (validVar _ _)))
      (validAll _ _ _ (templateValid _ _ _ _ (fun j=>Fin.cases (validVar _ _) (fun i=>(hxs i).1) j)))
    rw [rawAll,rawAll]
    change allN (eval y v) (Aperture.PRA.Packed.G (eval (mkSubst p x (mkVar y)) v))=allN (eval y v) (Aperture.PRA.Packed.G (eval (template o r (Fin.cases (mkVar y) xs)) v))
    rw [eq]
  rw [impCodeCongr v allEq rfl] at h
  exact h
/-- Convert the existing canonical existential formula to a fresh low
eigenvariable presentation. This implication is generated by the
actual negation congruence of the checked backwards universal renaming. -/
def directExToLow {n:Nat}(r:GraphMacro (n+1))(o y:PR k)(xs:Fin n→PR k):PR k :=
  let x:=childBinder o (.neg r)
  let A:=mkAll y (mkNeg (template o r (Fin.cases (mkVar y) xs)))
  let B:=mkAll x (mkNeg (template o r (Fin.cases (mkVar x) xs)))
  negCongrProof A B (directBinderRename (.neg r) o x y xs)

theorem directExToLowValid {n:Nat}(r:GraphMacro (n+1))(o y:PR k)(xs:Fin n→PR k)(v:Fin k→M)
    (hxs:∀i,LowTerm o (xs i) v)(hy:eval y v≤ₚeval o v)
    (hfree:∀i,at2 varPR (Aperture.PRA.Packed.G (eval (xs i) v)) (eval y v)=Z):
    VProof (eval (directExToLow r o y xs) v)
      (eval (mkImp (template o (exG r) xs) (mkEx y (template o r (Fin.cases (mkVar y) xs)))) v):=by
  let x:=childBinder o (.neg r)
  let A:=mkAll y (mkNeg (template o r (Fin.cases (mkVar y) xs)))
  let B:=mkAll x (mkNeg (template o r (Fin.cases (mkVar x) xs)))
  have hA:=validAll y (mkNeg (template o r (Fin.cases (mkVar y) xs))) v
    (validNeg _ _ (templateValid r o _ v (fun i=>Fin.cases (validVar _ _) (fun j=>(hxs j).1) i)))
  have hB:=validAll x (mkNeg (template o r (Fin.cases (mkVar x) xs))) v
    (validNeg _ _ (templateValid r o _ v (fun i=>Fin.cases (validVar _ _) (fun j=>(hxs j).1) i)))
  exact negCongrValid A B _ v hA hB
    (directBinderRenameValid (.neg r) o x y xs v hxs hy hfree (childBinderAbove o (.neg r) v))

theorem directAllFromLowValid {n:Nat}(r:GraphMacro (n+1))(o y:PR k)(xs:Fin n→PR k)(v:Fin k→M)
    (hxs:∀i,LowTerm o (xs i) v)(hy:eval y v≤ₚeval o v)
    (hfree:∀i,at2 varPR (Aperture.PRA.Packed.G (eval (xs i) v)) (eval y v)=Z):
    VProof (eval (directBinderRename r o (childBinder o r) y xs) v)
      (eval (mkImp (mkAll y (template o r (Fin.cases (mkVar y) xs))) (template o (.all r) xs)) v):=
  directBinderRenameValid r o (childBinder o r) y xs v hxs hy hfree (childBinderAbove o r v)
#print axioms directBinderRenameValid
#print axioms directExToLowValid
end PALogic.Schematic.Numeric
