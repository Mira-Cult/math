import OrdinalAnalysisAdaptersPAModel436.PAAlphaFresh
import OrdinalAnalysisAdaptersPAModel436.PAAlphaInverse

set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M] {k : Nat}

theorem alphaGuardedBoth (x y p : PR k) (v : Fin k→M)
    (hp : VForm (eval p v)) (hy : at2 freePR (G (eval p v)) (eval y v)=Z)
    (hforward : at2 safePR (G (eval p v)) (pairN (eval x v) (G (eval (mkVar y) v)))≠Z)
    (hxy : eval x v ≠ eval y v)
    (hs : at2 safePR (G (eval p v))
      (pairN (eval y v) (G (eval (mkVar x) v)))≠Z) :
    VProof (eval (alphaForwardProof x y p) v)
      (eval (mkImp (mkAll x p) (mkAll y (mkSubst p x (mkVar y)))) v) ∧
    VProof (eval (alphaBackwardProof x y p) v)
      (eval (mkImp (mkAll y (mkSubst p x (mkVar y))) (mkAll x p)) v) := by
  have hn := ((vFormIff _).mp hp).2
  constructor
  · apply alphaForwardValid _ _ _ v hp
    · exact hforward
    · rw [rawAll]
      change at2 freePR (pairN (lit 5) (pairN (eval x v) (G (eval p v)))) (eval y v)=Z
      rw [freeAll,ite_eq_right hxy.symm,hy]
  · let b := mkSubst p x (mkVar y)
    have hb := validSubst p x (mkVar y) v hp (validVar y v)
    have hf : at2 freePR (G (eval (mkAll y b) v)) (eval x v)=Z := by
      rw [rawAll]
      change at2 freePR (pairN (lit 5) (pairN (eval y v) (G (eval b v)))) (eval x v)=Z
      rw [freeAll,ite_eq_right hxy]
      unfold b
      rw [rawSubst,rawVar]
      exact formFreeRemoved (eval x v) _ (by change at2 varPR (pairN Z (eval y v)) (eval x v)=Z; rw [varVar,ite_eq_right hxy]) _ hn
    have hs' : at2 safePR (G (eval b v)) (pairN (eval y v) (G (eval (mkVar x) v)))≠Z := by
      unfold b
      rw [rawSubst]
      change at2 safePR (at2 formSubPR (G (eval p v))
        (pairN (eval x v) (G (eval (mkVar y) v))))
        (pairN (eval y v) (G (eval (mkVar x) v)))≠Z
      rwa [safeSubInvariant _ _ _ _ _ hn]
    have h := alphaForwardValid y x b v hb hs' hf
    have e : eval (mkSubst b y (mkVar x)) v=eval p v := by
      have hc := validSubst b y (mkVar x) v hb (validVar x v)
      have er : G (eval (mkSubst b y (mkVar x)) v)=G (eval p v) := by
        unfold b
        rw [rawSubst,rawSubst,rawVar,rawVar]
        change at2 formSubPR (at2 formSubPR (G (eval p v)) (pairN (eval x v) (pairN Z (eval y v))))
          (pairN (eval y v) (pairN Z (eval x v)))=G (eval p v)
        apply formRenameInverse _ _ hxy _ hn hy
        · rw [rawVar] at hforward; exact hforward
        · rw [rawVar] at hs; exact hs
      rw [←decodePair (eval (mkSubst b y (mkVar x)) v),←decodePair (eval p v),
        ((vFormIff _).mp hc).1,((vFormIff _).mp hp).1,er]
    change VProof (eval (alphaForwardProof y x b) v) (eval (mkImp (mkAll y b) (mkAll x p)) v)
    simpa only [mkImp,mkAll,canonFE,imp,all,binModel,rawModel,e] using h


#print axioms alphaGuardedBoth
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
