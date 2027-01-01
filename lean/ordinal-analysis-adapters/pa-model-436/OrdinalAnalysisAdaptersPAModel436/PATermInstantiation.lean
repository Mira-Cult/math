import OrdinalAnalysisAdaptersPAModel436.PANumeralTuple
import OrdinalAnalysisAdaptersPAModel436.PAModelFresh

/-! Literal arbitrary-term instantiation with actual capture guards, and
a guaranteed fresh-variable instance above the original raw formula.
All proofs are in arbitrary PRA models. -/
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M] {k : Nat}

def instTermForm (x p t : PR k) := mkSubst p x t
def instTermProof (x p c t : PR k) :=
  mpProof (mkAll x p) (instTermForm x p t) (allElimProof x t p) c

theorem instTermValid (x p c t : PR k) (v : Fin k→M)
    (hp : VForm (Aperture.PRA.eval p v))
    (ht : VTerm (Aperture.PRA.eval t v))
    (hc : VProof (Aperture.PRA.eval c v) (Aperture.PRA.eval (mkAll x p) v))
    (hs : at2 safePR (G (Aperture.PRA.eval p v))
      (pairN (Aperture.PRA.eval x v) (G (Aperture.PRA.eval t v)))≠Z) :
    VProof (Aperture.PRA.eval (instTermProof x p c t) v)
      (Aperture.PRA.eval (instTermForm x p t) v) :=
  mpProofValid _ _ _ _ v (allElimProofValid x t p v ht hp hs) hc (validSubst p x t v hp ht)

def instFreshVarProof (x p c y : PR k) := instTermProof x p c (mkVar y)
def instFreshVarForm (x p y : PR k) := instTermForm x p (mkVar y)

theorem instFreshVarValid (x p c y : PR k) (v : Fin k→M)
    (hp : VForm (Aperture.PRA.eval p v))
    (hc : VProof (Aperture.PRA.eval c v) (Aperture.PRA.eval (mkAll x p) v))
    (hy : G (Aperture.PRA.eval p v)<ₚ Aperture.PRA.eval y v) :
    VProof (Aperture.PRA.eval (instFreshVarProof x p c y) v)
      (Aperture.PRA.eval (instFreshVarForm x p y) v) := by
  apply instTermValid _ _ _ _ v hp (validVar y v) hc
  rw [rawVar]
  change at2 safePR (G (Aperture.PRA.eval p v))
    (pairN (Aperture.PRA.eval x v) (pairN Z (Aperture.PRA.eval y v)))≠Z
  have safe := safeBounded (Aperture.PRA.eval y v) (Aperture.PRA.eval x v)
    (pairN Z (Aperture.PRA.eval y v))
    (fun z hz=>by rw [varVar,ite_eq_right (ltNe hz)])
    (G (Aperture.PRA.eval p v)) hy ((vFormIff _).mp hp).2
  rw [safe]
  exact Equations.nz _

def topFreshName (f : PR k) : PR k := inc (raw f)
def instTopFreshProof (c f : PR k) := instFreshVarProof (topName f) (topBody f) c (topFreshName f)
def instTopFreshForm (f : PR k) := instFreshVarForm (topName f) (topBody f) (topFreshName f)

theorem instTopFreshValid (c f : PR k) (v : Fin k→M)
    (hc : VProof (Aperture.PRA.eval c v) (Aperture.PRA.eval f v))
    (htag : F (G (Aperture.PRA.eval f v))=lit 5) :
    VProof (Aperture.PRA.eval (instTopFreshProof c f) v)
      (Aperture.PRA.eval (instTopFreshForm f) v) := by
  have hf := (proofRead hc).2.2
  apply instFreshVarValid _ _ _ _ v (topBodyValid f v hf htag)
  · rw [topRecombine f v hf htag];exact hc
  · rw [topBodyRaw,topFreshName,incE,rawModel]
    let a := G (Aperture.PRA.eval f v)
    have hb := sndSmall (F (G a)) (G (G a))
    rw [decodePair] at hb
    have ha := sndSmall (F a) (G a)
    rw [decodePair] at ha
    exact leSucc (leTrans hb ha)

theorem instTopFreshRaw (f : PR k) (v : Fin k→M) :
    G (Aperture.PRA.eval (instTopFreshForm f) v) =
      at2 formSubPR (G (G (G (Aperture.PRA.eval f v))))
        (pairN (F (G (G (Aperture.PRA.eval f v)))) (pairN Z (S (G (Aperture.PRA.eval f v))))) := by
  rw [instTopFreshForm,instFreshVarForm,instTermForm,rawSubst,topBodyRaw,topNameEval,rawVar,
    topFreshName,incE,rawModel]
  rfl

#print axioms instTermValid
#print axioms instFreshVarValid
#print axioms instTopFreshValid
#print axioms instTopFreshRaw
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
