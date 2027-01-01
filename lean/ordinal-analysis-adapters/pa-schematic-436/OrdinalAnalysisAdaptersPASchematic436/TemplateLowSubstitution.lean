import OrdinalAnalysisAdaptersPASchematic436.GeneralTemplateSpecialization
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
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

theorem templateSubLow (o x u:PR k)(E:Nat→PR k)(p:PALogic.Spec.PA.Form)(v:Fin k→M)
    (he:∀ i,VTerm (eval (E i) v))(hu:VTerm (eval u v))
    (hx:eval x v≤ₚeval o v):
    eval (mkSubst (templateForm o E p) x u) v=
      eval (templateForm o (fun i=>substTermCode x u (E i)) p) v := by
  let a:M:=pairN (lit 0) (pairN (pairN (lit 1) Z) (pairN (lit 1) Z))
  have ha:at1 formHeightPR a≠Z:=by
    unfold a
    rw [formAtom _ _ 0 (Or.inl rfl),bPos]
    change at1 termHeightPR (pairN (S Z) Z)≠Z ∧ at1 termHeightPR (pairN (S Z) Z)≠Z
    rw [termZero]
    exact ⟨Equations.nz _,Equations.nz _⟩
  have hf:at2 freePR a (eval x v)=Z:=by unfold a;rw [freeAtom _ _ _ _ (Or.inl rfl),varZero,condZ]
  have hs:at2 safePR a (pairN Z (pairN Z (eval x v)))≠Z:=by
    unfold a
    rw [safeAtom _ _ _ _ (Or.inl rfl)]
    exact Equations.nz _
  apply canonicalFormulaEq (validSubst _ _ _ v (templateFormValid _ _ _ he p) hu)
    (templateFormValid _ _ _ (fun i=>substTermCodeValid _ _ _ v hu (he i)) p)
  rw [rawSubst,templateFormRaw a,templateFormRaw a]
  change at2 formSubPR _ (pairN (eval x v) (G (eval u v)))=_
  rw [schemaNormSub _ _ _ _ ha hx (.inr hf) hs]
  apply congrArg (schemaNormEnv a (eval o v) (ofPA p))
  funext i
  rw [substTermCodeRaw]

theorem templateSafeLow (o x u:PR k)(E:Nat→PR k)(p:PALogic.Spec.PA.Form)(v:Fin k→M)
    (hu:LowTerm o u v):
    at2 safePR (G (eval (templateForm o E p) v)) (pairN (eval x v) (G (eval u v)))≠Z := by
  rw [templateFormRaw (Z:M),schemaNormSafe (Z:M) (eval o v) (eval x v) (G (eval u v)) p _ hu.2]
  exact Equations.nz _

/-- Exact graph formula substitution at a low source name. This is the
literal original capture-safe source operation, with canonical terms. -/
theorem graphTemplateSubLow {n:Nat}(p:PR n)(o x u:PR k)(ts:Fin n→PR k)(out:PR k)(v:Fin k→M)
    (ht:∀ i,VTerm (eval (ts i) v))(ho:VTerm (eval out v))(hu:VTerm (eval u v))(hx:eval x v≤ₚeval o v):
    eval (mkSubst (graphTemplate p o ts out) x u) v=
      eval (graphTemplate p o (fun i=>substTermCode x u (ts i)) (substTermCode x u out)) v := by
  unfold graphTemplate
  let E:Nat→PR k:=fun i=>if h:i<n then ts ⟨i,h⟩ else if i=n then out else mkZero
  have hE:∀ i,VTerm (eval (E i) v):=by
    intro i;unfold E;split
    · exact ht _
    · split
      · exact ho
      · exact validZero _
  rw [templateSubLow _ _ _ _ _ _ hE hu hx]
  apply canonicalFormulaEq (templateFormValid _ _ _ (fun i=>substTermCodeValid _ _ _ _ hu (hE i)) _)
    (templateFormValid _ _ _ (by intro i;split
                                 · exact substTermCodeValid _ _ _ _ hu (ht _)
                                 · split
                                   · exact substTermCodeValid _ _ _ _ hu ho
                                   · exact validZero _) _)
  rw [templateFormRaw (Z:M),templateFormRaw (Z:M)]
  apply congrArg (schemaNormEnv Z (eval o v) _)
  funext i
  unfold E
  split
  · rfl
  · split
    · rfl
    · rw [substTermCodeRaw,rawZero,PALogic.Spec.PA.NumericSyntax.Model.subZero]

theorem graphTemplateSafeLow {n:Nat}(p:PR n)(o x u:PR k)(ts:Fin n→PR k)(out:PR k)(v:Fin k→M)
    (hu:LowTerm o u v):
    at2 safePR (G (eval (graphTemplate p o ts out) v)) (pairN (eval x v) (G (eval u v)))≠Z :=
  templateSafeLow _ _ _ _ _ _ hu

#print axioms graphTemplateSubLow
end PALogic.Schematic.Numeric
