import OrdinalAnalysisAdaptersPAModel436.DynamicDeduction
import OrdinalAnalysisAdaptersPAModel436.PASubstitutionValidModel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

/-- Generalization under a fixed context, with real checker free-variable guard. -/
def allCtxProof (x g p c:PR k) : PR k :=
  impChainProof g (mkAll x g) (mkAll x p) (allVacuousProof x g) (allLiftProof x g p c)
theorem allCtxValid (x g p c:PR k)(v:Fin k→M)
    (hg:VForm (eval g v))(hp:VForm (eval p v))
    (hf:at2 freePR (G (eval g v)) (eval x v)=Z)
    (hc:VProof (eval c v) (eval (mkImp g p) v)) :
    VProof (eval (allCtxProof x g p c) v) (eval (mkImp g (mkAll x p)) v) :=
  impChainValid _ _ _ _ _ v hg (validAll x g v hg) (validAll x p v hp)
    (allVacuousProofValid _ _ v hg hf) (allLiftValid _ _ _ _ v hg hp hc)

/-- Existential elimination from an actual implication certificate.
The conclusion must be free of the witness variable. -/
def exElimCode (x p q c:PR k):PR k :=
  let a:=mkNeg q
  let b:=mkNeg p
  let z:=mkAll x b
  mpProof (mkImp a (mkNeg (mkNeg z))) (mkImp (mkNeg z) q) (k3Proof (mkNeg z) q)
    (impChainProof a z (mkNeg (mkNeg z))
      (allCtxProof x a b (negCongrProof p q c)) (dniProof z))
-- Above k3 needs (¬q→¬¬z), not (¬q→z).
theorem exElimCodeExact (x p q c:PR k)(v:Fin k→M)
    (hp:VForm (eval p v))(hq:VForm (eval q v))
    (hf:at2 freePR (G (eval q v)) (eval x v)=Z)
    (hc:VProof (eval c v) (eval (mkImp p q) v)) :
    VProof (eval (exElimCode x p q c) v) (eval (mkImp (mkEx x p) q) v) := by
  unfold exElimCode mkEx
  let a:=mkNeg q
  let b:=mkNeg p
  let z:=mkAll x b
  have ha:=validNeg q v hq
  have hb:=validNeg p v hp
  have hz:=validAll x b v hb
  have hfree: at2 freePR (G (eval a v)) (eval x v)=Z := by
    unfold a
    simp only [mkNeg,canonFE,PALogic.Spec.PA.Certificate.NumericalCheck.neg,taggedModel,rawModel,sndPair,freeNeg]
    exact hf
  have ht := allCtxValid x a b (negCongrProof p q c) v ha hb hfree (negCongrValid p q c v hp hq hc)
  have hh := impChainValid a z (mkNeg (mkNeg z)) _ _ v ha hz (validNeg _ v (validNeg _ v hz)) ht (dniValid z v hz)
  apply mpProofValid
  · exact k3ProofValid _ _ v (validNeg _ v hz) hq
  · exact hh
  · exact validImp _ _ v (validNeg _ v hz) hq

/-- Numerical proof of exchange of two implications. -/
def exchangeTree (g p q c:PR k) : CodeDeriv [] (mkImp p (mkImp g q)) :=
  let d:CodeDeriv [g,p] q :=
    .mp (.mp (.raw _ c) (.hyp (.here [p]))) (.hyp (.there (.here [])))
  d.deduce.deduce
def exchangeProof (g p q c:PR k) : PR k := (exchangeTree g p q c).close

theorem exchangeValid (g p q c:PR k)(v:Fin k→M)
    (hg:VForm (eval g v))(hp:VForm (eval p v))(hq:VForm (eval q v))
    (hc:VProof (eval c v) (eval (mkImp g (mkImp p q)) v)) :
    VProof (eval (exchangeProof g p q c) v) (eval (mkImp p (mkImp g q)) v) := by
  let d:CodeDeriv [g,p] q :=
    .mp (.mp (.raw _ c) (.hyp (.here [p]))) (.hyp (.there (.here [])))
  have hd:d.Good v:=⟨⟨⟨validImp _ _ v hg (validImp _ _ v hp hq),hc⟩,hg,validImp _ _ v hp hq⟩,hp,hq⟩
  exact (d.deduce.deduce).closeValid v (d.deduce.deduceGood v hp (d.deduceGood v hg hd))

/-- Existential elimination under the actual fixed context. -/
def exCtxElim (x g p q c:PR k):PR k :=
  exchangeProof (mkEx x p) g q
    (exElimCode x p (mkImp g q) (exchangeProof g p q c))

theorem exCtxElimValid (x g p q c:PR k)(v:Fin k→M)
    (hg:VForm (eval g v))(hp:VForm (eval p v))(hq:VForm (eval q v))
    (hfg:at2 freePR (G (eval g v)) (eval x v)=Z)
    (hfq:at2 freePR (G (eval q v)) (eval x v)=Z)
    (hc:VProof (eval c v) (eval (mkImp g (mkImp p q)) v)) :
    VProof (eval (exCtxElim x g p q c) v) (eval (mkImp g (mkImp (mkEx x p) q)) v) := by
  have hf:at2 freePR (G (eval (mkImp g q) v)) (eval x v)=Z := by
    simp only [mkImp,canonFE,imp,binModel,rawModel,sndPair,freeImp,hfg,hfq,condZ]
  exact exchangeValid _ _ _ _ v (validEx x p v hp) hg hq
    (exElimCodeExact _ _ _ _ v hp (validImp _ _ v hg hq) hf (exchangeValid _ _ _ _ v hg hp hq hc))

/-- Universal instantiation of a negation is the exact original
substitution of its body. Both outputs are canonical. -/
theorem substNegExact (x t p:PR k)(v:Fin k→M) :
    eval (mkSubst (mkNeg p) x t) v=eval (mkNeg (mkSubst p x t)) v := by
  simp only [mkSubst,mkNeg,canonFE,PALogic.Spec.PA.Certificate.NumericalCheck.neg,taggedModel,
    rawModel,sndPair,subst,twoE,pairE,subNeg]

/-- Witness introduction for literal existential syntax. -/
def exIntroCode (x t p:PR k):PR k :=
  let q:=mkSubst p x t
  let a:=mkAll x (mkNeg p)
  impChainProof q (mkNeg (mkNeg q)) (mkEx x p)
    (dniProof q) (negCongrProof a (mkNeg q) (allElimProof x t (mkNeg p)))

theorem exIntroCodeValid (x t p:PR k)(v:Fin k→M)
    (hp:VForm (eval p v))(ht:VTerm (eval t v))
    (safe:at2 safePR (G (eval p v)) (pairN (eval x v) (G (eval t v))) ≠ Z) :
    VProof (eval (exIntroCode x t p) v) (eval (mkImp (mkSubst p x t) (mkEx x p)) v) := by
  let q:=mkSubst p x t
  let a:=mkAll x (mkNeg p)
  have hq:=validSubst p x t v hp ht
  have ha:=validAll x (mkNeg p) v (validNeg p v hp)
  have hs:at2 safePR (G (eval (mkNeg p) v)) (pairN (eval x v) (G (eval t v))) ≠ Z := by
    simp only [mkNeg,canonFE,PALogic.Spec.PA.Certificate.NumericalCheck.neg,taggedModel,rawModel,sndPair,safeNeg]
    exact safe
  have h:=allElimProofValid x t (mkNeg p) v ht (validNeg p v hp) hs
  have hh: VProof (eval (allElimProof x t (mkNeg p)) v) (eval (mkImp a (mkNeg q)) v) := by
    unfold a q
    simp only [mkImp,canonFE,imp,binModel,rawModel,substNegExact] at h ⊢
    exact h
  exact impChainValid _ _ _ _ _ v hq (validNeg _ v (validNeg _ v hq)) (validEx x p v hp)
    (dniValid q v hq) (negCongrValid _ _ _ v ha (validNeg q v hq) hh)
def exLiftProof (x p q c:PR k):PR k :=
  negCongrProof (mkAll x (mkNeg q)) (mkAll x (mkNeg p))
    (allLiftProof x (mkNeg q) (mkNeg p) (negCongrProof p q c))

theorem exLiftValid (x p q c:PR k)(v:Fin k→M)
    (hp:VForm (eval p v))(hq:VForm (eval q v))
    (hc:VProof (eval c v) (eval (mkImp p q) v)) :
    VProof (eval (exLiftProof x p q c) v) (eval (mkImp (mkEx x p) (mkEx x q)) v) :=
  negCongrValid _ _ _ v (validAll _ _ v (validNeg _ v hq)) (validAll _ _ v (validNeg _ v hp))
    (allLiftValid _ _ _ _ v (validNeg _ v hq) (validNeg _ v hp) (negCongrValid _ _ _ v hp hq hc))

/-- Combine two independently quantified actual witness derivations.
Freshness is stated using the original numerical free-variable test. -/
def combineWitnessProof (x y p q z c:PR k):PR k :=
  exchangeProof (mkEx y q) (mkEx x p) z
    (exCtxElim x (mkEx y q) p z
      (exchangeProof p (mkEx y q) z (exCtxElim y p q z c)))

theorem combineWitnessValid (x y p q z c:PR k)(v:Fin k→M)
    (hp:VForm (eval p v))(hq:VForm (eval q v))(hz:VForm (eval z v))
    (hpy:at2 freePR (G (eval p v)) (eval y v)=Z)
    (hqx:at2 freePR (G (eval (mkEx y q) v)) (eval x v)=Z)
    (hzx:at2 freePR (G (eval z v)) (eval x v)=Z)
    (hzy:at2 freePR (G (eval z v)) (eval y v)=Z)
    (hc:VProof (eval c v) (eval (mkImp p (mkImp q z)) v)) :
    VProof (eval (combineWitnessProof x y p q z c) v)
      (eval (mkImp (mkEx x p) (mkImp (mkEx y q) z)) v) := by
  have hep:=validEx x p v hp
  have heq:=validEx y q v hq
  exact exchangeValid _ _ _ _ v heq hep hz
    (exCtxElimValid _ _ _ _ _ v heq hp hz hqx hzx
      (exchangeValid _ _ _ _ v hp heq hz
        (exCtxElimValid _ _ _ _ _ v hp hq hz hpy hzy hc)))

#print axioms combineWitnessValid
#print axioms exLiftValid
#print axioms allCtxValid
#print axioms exElimCodeExact
#print axioms exchangeValid
#print axioms exCtxElimValid
#print axioms exIntroCodeValid

end PALogic.Spec.PA.Certificate.NumericalCheck.Model
