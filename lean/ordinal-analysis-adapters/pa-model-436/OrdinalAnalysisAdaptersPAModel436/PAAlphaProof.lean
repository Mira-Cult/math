import OrdinalAnalysisAdaptersPAModel436.PATermInstantiation

/-! Literal capture-guarded alpha conversion and implication composition. -/
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M] {k : Nat}

def impChainProof (p q r c d : PR k) : PR k :=
  let z := mkImp q r
  let a := mkImp p z
  let b := mkImp p q
  let e := mkImp p r
  mpProof b e (mpProof a (mkImp b e) (k2Proof p q r)
    (mpProof z a (k1Proof z p) d)) c

theorem impChainValid (p q r c d : PR k) (v : Fin k→M)
    (hp : VForm (eval p v)) (hq : VForm (eval q v)) (hr : VForm (eval r v))
    (hc : VProof (eval c v) (eval (mkImp p q) v))
    (hd : VProof (eval d v) (eval (mkImp q r) v)) :
    VProof (eval (impChainProof p q r c d) v) (eval (mkImp p r) v) := by
  unfold impChainProof
  have hz := validImp q r v hq hr
  have ha := validImp p (mkImp q r) v hp hz
  have hb := validImp p q v hp hq
  have he := validImp p r v hp hr
  exact mpProofValid _ _ _ _ v
    (mpProofValid _ _ _ _ v (k2ProofValid p q r v hp hq hr)
      (mpProofValid _ _ _ _ v (k1ProofValid _ p v hz hp) hd ha)
      (validImp _ _ v hb he)) hc he

def allLiftProof (x p q c : PR k) : PR k :=
  mpProof (mkAll x (mkImp p q)) (mkImp (mkAll x p) (mkAll x q))
    (allDistProof x p q) (genProof x (mkImp p q) c)

theorem allLiftValid (x p q c : PR k) (v : Fin k→M)
    (hp : VForm (eval p v)) (hq : VForm (eval q v))
    (hc : VProof (eval c v) (eval (mkImp p q) v)) :
    VProof (eval (allLiftProof x p q c) v) (eval (mkImp (mkAll x p) (mkAll x q)) v) :=
  mpProofValid _ _ _ _ v (allDistProofValid x p q v hp hq)
    (genProofValid _ _ _ v hc)
    (validImp _ _ v (validAll x p v hp) (validAll x q v hq))

def alphaForwardProof (x y p : PR k) : PR k :=
  let a := mkAll x p
  let b := mkSubst p x (mkVar y)
  impChainProof a (mkAll y a) (mkAll y b)
    (allVacuousProof y a) (allLiftProof y a b (allElimProof x (mkVar y) p))

theorem alphaForwardValid (x y p : PR k) (v : Fin k→M)
    (hp : VForm (eval p v))
    (hs : at2 safePR (G (eval p v)) (pairN (eval x v) (G (eval (mkVar y) v))) ≠ Z)
    (hf : at2 freePR (G (eval (mkAll x p) v)) (eval y v) = Z) :
    VProof (eval (alphaForwardProof x y p) v)
      (eval (mkImp (mkAll x p) (mkAll y (mkSubst p x (mkVar y)))) v) := by
  unfold alphaForwardProof
  have ha := validAll x p v hp
  have hb := validSubst p x (mkVar y) v hp (validVar y v)
  exact impChainValid _ _ _ _ _ v ha (validAll y _ v ha) (validAll y _ v hb)
    (allVacuousProofValid y _ v ha hf)
    (allLiftValid y _ _ _ v ha hb (allElimProofValid x _ p v (validVar y v) hp hs))

#print axioms impChainValid
#print axioms allLiftValid
#print axioms alphaForwardValid
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
