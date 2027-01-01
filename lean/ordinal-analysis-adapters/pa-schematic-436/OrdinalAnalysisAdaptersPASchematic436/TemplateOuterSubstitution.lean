import OrdinalAnalysisAdaptersPASchematic436.TemplateLowSubstitution
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open L2Logic.L2
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

/-- Substitution at an outer canonical binder above every binder of a
normalized formula. This is complementary to the low-free-variable
specialization theorem. The size certificate is structural, not a
guess that two binders have different names. -/
theorem schemaNormSubAbove (a o x u:M)(ha:at1 formHeightPR a≠Z)
    (hf:x=Z ∨ at2 freePR a x=Z)
    (hs:at2 safePR a (pairN Z (pairN Z x))≠Z)(p:Form)(E:Nat→M)
    (hx:o⊕ₚschemaSize a p<ₚx):
    at2 formSubPR (schemaNormEnv a o p E) (pairN x u)=
      schemaNormEnv a o p (fun i=>at2 termSubPR (E i) (pairN x u)) := by
  induction p generalizing E with
  | eq t v=>rw [schemaNormEnv,schemaNormEnv,subAtom 0 _ _ _ (Or.inl rfl),termEnvMap,termEnvMap]
  | lt t v=>rw [schemaNormEnv,schemaNormEnv,subAtom 1 _ _ _ (Or.inr rfl),termEnvMap,termEnvMap]
  | mem t X=>rw [schemaNormEnv,schemaNormEnv,formComposeFree Z _ x u _ ha hf hs,termEnvMap]
  | imp p q ih jh=>
    have hp:o⊕ₚschemaSize a p<ₚx:=ltOfLELT (leAddLeft o (leTrans (leParts _ _) (leStep _))) hx
    have hq:o⊕ₚschemaSize a q<ₚx:=ltOfLELT (leAddLeft o (leTrans (leParts' _ _) (leStep _))) hx
    rw [schemaNormEnv,schemaNormEnv,subImp,ih _ hp,jh _ hq]
  | neg p ih=>
    have hp:o⊕ₚschemaSize a p<ₚx:=ltOfLELT (leAddLeft o (leStep _)) hx
    rw [schemaNormEnv,schemaNormEnv,subNeg,ih _ hp]
  | all0 b p ih=>
    let y:=o⊕ₚS (schemaSize a p)
    have hy:y<ₚx:=hx
    have hp:o⊕ₚschemaSize a p<ₚx:=ltOfLELT (leAddLeft o (leStep _)) hy
    rw [schemaNormEnv,schemaNormEnv]
    change at2 formSubPR (pairN (lit 5) (pairN y (schemaNormEnv a o p (envSet E b (pairN Z y))))) (pairN x u)=
      pairN (lit 5) (pairN y (schemaNormEnv a o p (envSet (fun i=>at2 termSubPR (E i) (pairN x u)) b (pairN Z y))))
    rw [subAll,ite_eq_right (ltNe hy).symm,ih _ hp]
    congr 2
    apply congrArg (schemaNormEnv a o p)
    funext i
    unfold envSet
    by_cases e:i=b
    · rw [ite_eq_left e,ite_eq_left e,subVar,ite_eq_right (ltNe hy).symm]
    · rw [ite_eq_right e,ite_eq_right e]
  | all1 X p ih=>exact ih E hx

theorem templateSubAbove (o x u:PR k)(E:Nat→PR k)(p:PALogic.Spec.PA.Form)(v:Fin k→M)
    (he:∀ i,VTerm (eval (E i) v))(hu:VTerm (eval u v))
    (hx:eval o v⊕ₚeval (templateSizeCode p) v<ₚeval x v):
    eval (mkSubst (templateForm o E p) x u) v=
      eval (templateForm o (fun i=>substTermCode x u (E i)) p) v:=by
  let a:M:=pairN (lit 0) (pairN (pairN (lit 1) Z) (pairN (lit 1) Z))
  have ha:at1 formHeightPR a≠Z:=by
    unfold a;rw [formAtom _ _ 0 (Or.inl rfl),bPos]
    change at1 termHeightPR (pairN (S Z) Z)≠Z ∧ at1 termHeightPR (pairN (S Z) Z)≠Z
    rw [termZero];exact ⟨Equations.nz _,Equations.nz _⟩
  have hf:at2 freePR a (eval x v)=Z:=by unfold a;rw [freeAtom _ _ _ _ (Or.inl rfl),varZero,condZ]
  have hs:at2 safePR a (pairN Z (pairN Z (eval x v)))≠Z:=by unfold a;rw [safeAtom _ _ _ _ (Or.inl rfl)];exact Equations.nz _
  have hxx:eval o v⊕ₚschemaSize a (ofPA p)<ₚeval x v:=by
    rw [←templateSizeExact a];exact hx
  apply canonicalFormulaEq (validSubst _ _ _ v (templateFormValid _ _ _ he p) hu)
    (templateFormValid _ _ _ (fun i=>substTermCodeValid _ _ _ _ hu (he i)) p)
  rw [rawSubst,templateFormRaw a,templateFormRaw a]
  change at2 formSubPR _ (pairN (eval x v) (G (eval u v)))=_
  rw [schemaNormSubAbove _ _ _ _ ha (.inr hf) hs _ _ hxx]
  apply congrArg (schemaNormEnv a (eval o v) (ofPA p))
  funext i;rw [substTermCodeRaw]
#print axioms schemaNormSubAbove
#print axioms templateSubAbove
end PALogic.Schematic.Numeric
