import OrdinalAnalysisAdaptersPAClockReflection436.DirectTemplateOuter
import OrdinalAnalysisAdaptersPAModel436.QuantifiedProofLogic
import OrdinalAnalysisAdaptersPASchematic436.GraphLawCongruence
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
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

theorem directTemplateCongr {n:Nat}(r:GraphMacro n)(o:PR k)(xs ys:Fin n→PR k)(v:Fin k→M)
    (hx:∀i,VTerm (eval (xs i) v))(hy:∀i,VTerm (eval (ys i) v))
    (h:∀i,eval (xs i) v=eval (ys i) v):
    eval (template o r xs) v=eval (template o r ys) v:=by
  rw [directTemplatePosEq _ _ _ _ hx,directTemplatePosEq _ _ _ _ hy]
  apply templateFormCongr _ _ _ _ _ (termPosEnvValid _ _ hx) (termPosEnvValid _ _ hy)
  intro i;unfold termPosEnv;split
  · exact h _
  · rfl

theorem termSubstitutionAbove (o x u t:PR k)(v:Fin k→M)
    (ht:LowTerm o t v)(hu:VTerm (eval u v))(hx:eval o v<ₚeval x v):
    eval (substTermCode x u t) v=eval t v:=by
  apply canonicalTermEq (substTermCodeValid _ _ _ _ hu ht.1) ht.1
  rw [substTermCodeRaw]
  exact termSubAbsent _ _ _ ((vTermIff _).mp ht.1).2 (ht.2 _ hx)

/-- Substitute a low witness into the actual outer normalized binder.
All other arguments are low, so syntactic substitution leaves them
literally unchanged. The binder is chosen by the existing size rule. -/
theorem directChildSubstitution {n:Nat}(r:GraphMacro (n+1))(o x t:PR k)(xs:Fin n→PR k)(v:Fin k→M)
    (ht:VTerm (eval t v))(hxs:∀ i,LowTerm o (xs i) v)
    (hx:eval o v⊕ₚeval (sizeCode r :PR k) v<ₚeval x v):
    eval (mkSubst (template o r (Fin.cases (mkVar x) xs)) x t) v=
      eval (template o r (Fin.cases t xs)) v:=by
  let ys:Fin (n+1)→PR k:=Fin.cases (mkVar x) xs
  have hy:∀ i,VTerm (eval (ys i) v):=by intro i;exact Fin.cases (validVar _ _) (fun j=>(hxs j).1) i
  have hx':eval o v<ₚeval x v:=ltOfLELT (leParts _ _) hx
  rw [directTemplateSubAbove _ _ _ _ _ _ hy ht hx]
  apply directTemplateCongr _ _ _ _ _ (fun i=>substTermCodeValid _ _ _ _ ht (hy i))
    (fun i=>Fin.cases ht (fun j=>(hxs j).1) i)
  intro j
  refine Fin.cases ?_ (fun i=>?_) j
  · apply canonicalTermEq (substTermCodeValid _ _ _ _ ht (validVar _ _)) ht
    rw [substTermCodeRaw,rawVar,varN]
    change at2 termSubPR (pairN Z (eval x v)) (pairN (eval x v) (G (eval t v)))=_
    rw [subVar,ite_eq_left rfl]
  · exact termSubstitutionAbove o x t (xs i) v (hxs i) ht hx'

def directExIntro {n:Nat}(r:GraphMacro (n+1))(o t:PR k)(xs:Fin n→PR k):PR k:=
  let x:=childBinder o (.neg r)
  exIntroCode x t (template o r (Fin.cases (mkVar x) xs))
theorem directExIntroValid {n:Nat}(r:GraphMacro (n+1))(o t:PR k)(xs:Fin n→PR k)(v:Fin k→M)
    (ht:LowTerm o t v)(hxs:∀i,LowTerm o (xs i) v):
    VProof (eval (directExIntro r o t xs) v)
      (eval (mkImp (template o r (Fin.cases t xs)) (template o (exG r) xs)) v):=by
  let x:=childBinder o (.neg r)
  let p:=template o r (Fin.cases (mkVar x) xs)
  have hargs:∀j,VTerm (eval (Fin.cases (mkVar x) xs j) v):=fun j=>Fin.cases (validVar _ _) (fun i=>(hxs i).1) j
  have hp:=templateValid r o (Fin.cases (mkVar x) xs) v hargs
  have hx:eval o v⊕ₚeval (sizeCode r :PR k) v<ₚeval x v:=by
    have h:=childBinderAbove o (.neg r) v
    rw [sizeCode,incE] at h
    exact ltOfLELT (leAddLeft _ (leStep _)) h
  have eq:=directChildSubstitution r o x t xs v ht.1 hxs hx
  have h:=exIntroCodeValid x t p v hp ht.1 (directTemplateSafeLow r o x t _ v hargs ht)
  rw [impCodeCongr v eq rfl] at h
  exact h

def directAllElim {n:Nat}(r:GraphMacro (n+1))(o t:PR k)(xs:Fin n→PR k):PR k:=
  let x:=childBinder o r
  allElimProof x t (template o r (Fin.cases (mkVar x) xs))
theorem directAllElimValid {n:Nat}(r:GraphMacro (n+1))(o t:PR k)(xs:Fin n→PR k)(v:Fin k→M)
    (ht:LowTerm o t v)(hxs:∀i,LowTerm o (xs i) v):
    VProof (eval (directAllElim r o t xs) v)
      (eval (mkImp (template o (.all r) xs) (template o r (Fin.cases t xs))) v):=by
  let x:=childBinder o r
  let p:=template o r (Fin.cases (mkVar x) xs)
  have hargs:∀j,VTerm (eval (Fin.cases (mkVar x) xs j) v):=fun j=>Fin.cases (validVar _ _) (fun i=>(hxs i).1) j
  have hp:=templateValid r o (Fin.cases (mkVar x) xs) v hargs
  have eq:=directChildSubstitution r o x t xs v ht.1 hxs (childBinderAbove o r v)
  have h:=allElimProofValid x t p v ht.1 hp (directTemplateSafeLow r o x t _ v hargs ht)
  rw [impCodeCongr v rfl eq] at h
  exact h
#print axioms directExIntroValid
#print axioms directAllElimValid
end PALogic.Schematic.Numeric
