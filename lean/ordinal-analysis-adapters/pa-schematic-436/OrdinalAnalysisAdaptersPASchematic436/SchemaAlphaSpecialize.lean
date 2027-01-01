import OrdinalAnalysisAdaptersPASchematic436.SchemaAlphaInitial

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]

def initialEnv (v : Fin 1→M) (i : Nat) : M := pairN Z (varName v i)

theorem schemaNormSubShift (v : Fin 1→M) (h : VForm (v 0)) (o : M) (x : Nat)
    (hx : varName v x<ₚo) (t : M) (p : Form) (E : Nat→M) :
    at2 formSubPR (schemaNormEnv (at2 logicalAlphaRawPR (G (v 0)) o) o p E) (pairN (varName v x) t) =
      schemaNormEnv (at2 logicalAlphaRawPR (G (v 0)) o) o p
        (fun i=>at2 termSubPR (E i) (pairN (varName v x) t)) := by
  have hv := ((vFormIff _).mp h).2
  apply schemaNormSub _ _ _ _ (logicalAlphaValidRaw o _ hv) (leTrans (leStep _) hx)
  · exact Or.inr (logicalAlphaFreeLow o _ (leTrans (leStep _) hx) _ hv (formFreeAbove _ _ (lowLtShift v x) hv))
  · rw [logicalAlphaSafeOutside o Z _ _ hv (Or.inl (leTrans (leStep _) hx))]
    exact Equations.nz _

theorem envSubInitial (v : Fin 1→M) (x : Nat) (t : M) :
    (fun i=>at2 termSubPR (initialEnv v i) (pairN (varName v x) t)) =
      envSet (initialEnv v) x t := by
  funext i
  unfold initialEnv envSet
  rw [subVar]
  by_cases e : i=x
  · subst i;rw [ite_eq_left rfl,ite_eq_left rfl]
  · rw [ite_eq_right e,ite_eq_right (fun f=>e (shiftedInjective v x i f).symm)]

theorem schemaNormSpecialize (v : Fin 1→M) (h : VForm (v 0)) (o : M)
    (ha : G (v 0)<ₚo) (p : Form) (hp : rawForm v p<ₚo)
    (x : Nat) (hx : varName v x<ₚo) (t : M) (ht : at1 termHeightPR t≠Z)
    (hs : at2 safePR (rawForm v p) (pairN (varName v x) t)≠Z) :
    at2 logicalAlphaRawPR (at2 formSubPR (rawForm v p) (pairN (varName v x) t)) o =
      schemaNormEnv (at2 logicalAlphaRawPR (G (v 0)) o) o p (envSet (initialEnv v) x t) := by
  rw [logicalAlphaSubstitute o _ t hx ht _ hp ((vFormIff _).mp (formulaValid v h p)).2 hs,
    schemaNormInitial v h o ha p hp]
  change at2 formSubPR (schemaNormEnv _ o p (initialEnv v)) (pairN (varName v x) t)=_
  rw [schemaNormSubShift v h o x hx t p (initialEnv v),envSubInitial]

theorem schemaNormSpecializeTwo (v : Fin 1→M) (h : VForm (v 0)) (o : M)
    (ha : G (v 0)<ₚo) (p : Form) (hp : rawForm v p<ₚo)
    (x y : Nat) (hx : varName v x<ₚo) (hy : varName v y<ₚo)
    (t u : M) (ht : at1 termHeightPR t≠Z) (hu : at1 termHeightPR u≠Z)
    (hs : at2 safePR (rawForm v p) (pairN (varName v x) t)≠Z)
    (hr : at2 safePR (at2 formSubPR (rawForm v p) (pairN (varName v x) t)) (pairN (varName v y) u)≠Z)
    (hb : at2 formSubPR (rawForm v p) (pairN (varName v x) t)<ₚo)
    (hxy : x≠y) (hf : at2 varPR t (varName v y)=Z) :
    at2 logicalAlphaRawPR
      (at2 formSubPR (at2 formSubPR (rawForm v p) (pairN (varName v x) t)) (pairN (varName v y) u)) o =
      schemaNormEnv (at2 logicalAlphaRawPR (G (v 0)) o) o p (envSet (envSet (initialEnv v) x t) y u) := by
  rw [logicalAlphaSubstitute o _ u hy hu _ hb (formSubHeight _ _ ht _ ((vFormIff _).mp (formulaValid v h p)).2) hr,
    schemaNormSpecialize v h o ha p hp x hx t ht hs,schemaNormSubShift v h o y hy u p _]
  apply congrArg (schemaNormEnv _ o p)
  funext i
  unfold envSet
  by_cases e : i=y
  · subst i
    rw [ite_eq_right hxy.symm,ite_eq_left rfl,initialEnv,subVar,ite_eq_left rfl]
  · rw [ite_eq_right e]
    by_cases f : i=x
    · rw [ite_eq_left f,termSubAbsent _ _ _ ht hf]
    · rw [ite_eq_right f,initialEnv,subVar,ite_eq_right (fun g=>e (shiftedInjective v y i g).symm)]

#print axioms schemaNormSpecialize
#print axioms schemaNormSpecializeTwo
end PALogic.Schematic.Numeric
