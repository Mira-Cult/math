import OrdinalAnalysisAdaptersPAModel436.PAPropositionalProof
import OrdinalAnalysisAdaptersPAModel436.PAModelSubSelf
import OrdinalAnalysisAdaptersPAModel436.PAModelFreeRemoved
import OrdinalAnalysisAdaptersPAModel436.PAModelSafeInvariant

set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M] {k : Nat}

def alphaBackwardProof (x y p : PR k) : PR k :=
  alphaForwardProof y x (mkSubst p x (mkVar y))

theorem alphaFreshBoth (x y p : PR k) (v : Fin k→M)
    (hp : VForm (eval p v)) (hy : G (eval p v)<ₚ eval y v)
    (hxy : eval x v ≠ eval y v)
    (hs : at2 safePR (G (eval (mkSubst p x (mkVar y)) v))
      (pairN (eval y v) (G (eval (mkVar x) v)))≠Z) :
    VProof (eval (alphaForwardProof x y p) v)
      (eval (mkImp (mkAll x p) (mkAll y (mkSubst p x (mkVar y)))) v) ∧
    VProof (eval (alphaBackwardProof x y p) v)
      (eval (mkImp (mkAll y (mkSubst p x (mkVar y))) (mkAll x p)) v) := by
  have hn := ((vFormIff _).mp hp).2
  constructor
  · apply alphaForwardValid _ _ _ v hp
    · rw [rawVar]
      change at2 safePR (G (eval p v)) (pairN (eval x v) (pairN Z (eval y v)))≠Z
      rw [safeBounded (eval y v) (eval x v) (pairN Z (eval y v))
        (fun z hz=>by rw [varVar,ite_eq_right (ltNe hz)]) _ hy hn]
      exact Equations.nz _
    · rw [rawAll]
      change at2 freePR (pairN (lit 5) (pairN (eval x v) (G (eval p v)))) (eval y v)=Z
      rw [freeAll,ite_eq_right hxy.symm,formFreeAbove _ _ hy hn]
  · let b := mkSubst p x (mkVar y)
    have hb := validSubst p x (mkVar y) v hp (validVar y v)
    have hf : at2 freePR (G (eval (mkAll y b) v)) (eval x v)=Z := by
      rw [rawAll]
      change at2 freePR (pairN (lit 5) (pairN (eval y v) (G (eval b v)))) (eval x v)=Z
      rw [freeAll,ite_eq_right hxy]
      unfold b
      rw [rawSubst,rawVar]
      exact formFreeRemoved (eval x v) _ (by change at2 varPR (pairN Z (eval y v)) (eval x v)=Z; rw [varVar,ite_eq_right hxy]) _ hn
    have h := alphaForwardValid y x b v hb hs hf
    have e : eval (mkSubst b y (mkVar x)) v=eval p v := by
      have hc := validSubst b y (mkVar x) v hb (validVar x v)
      have er : G (eval (mkSubst b y (mkVar x)) v)=G (eval p v) := by
        unfold b
        rw [rawSubst,rawSubst,rawVar,rawVar]
        change at2 formSubPR (at2 formSubPR (G (eval p v)) (pairN (eval x v) (pairN Z (eval y v))))
          (pairN (eval y v) (pairN Z (eval x v)))=G (eval p v)
        rw [formComposeAbove _ _ _ _ _ hy hn,subVar,ite_eq_left rfl,formSelf _ _ hn]
      rw [←decodePair (eval (mkSubst b y (mkVar x)) v),←decodePair (eval p v),
        ((vFormIff _).mp hc).1,((vFormIff _).mp hp).1,er]
    change VProof (eval (alphaForwardProof y x b) v) (eval (mkImp (mkAll y b) (mkAll x p)) v)
    simpa only [mkImp,mkAll,canonFE,imp,all,binModel,rawModel,e] using h

theorem alphaFreshBothGuard (x y p : PR k) (v : Fin k→M)
    (hp : VForm (eval p v)) (hy : G (eval p v)<ₚ eval y v)
    (hxy : eval x v ≠ eval y v)
    (hs : at2 safePR (G (eval p v))
      (pairN (eval y v) (G (eval (mkVar x) v)))≠Z) :
    VProof (eval (alphaForwardProof x y p) v)
      (eval (mkImp (mkAll x p) (mkAll y (mkSubst p x (mkVar y)))) v) ∧
    VProof (eval (alphaBackwardProof x y p) v)
      (eval (mkImp (mkAll y (mkSubst p x (mkVar y))) (mkAll x p)) v) := by
  apply alphaFreshBoth x y p v hp hy hxy
  rw [rawSubst]
  change at2 safePR (at2 formSubPR (G (eval p v))
    (pairN (eval x v) (G (eval (mkVar y) v))))
    (pairN (eval y v) (G (eval (mkVar x) v)))≠Z
  rw [safeSubInvariant _ _ _ _ _ ((vFormIff _).mp hp).2]
  exact hs

#print axioms alphaFreshBothGuard
#print axioms alphaFreshBoth
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
