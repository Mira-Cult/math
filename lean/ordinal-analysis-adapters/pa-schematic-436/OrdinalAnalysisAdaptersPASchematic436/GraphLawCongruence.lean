import OrdinalAnalysisAdaptersPASchematic436.GraphLawParity

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M] {k : Nat}

theorem graphTemplateCongr {m : Nat} (p : PR m) (o o' : PR k) (ts us : Fin m→PR k) (t u : PR k) (v : Fin k→M)
    (hT : ∀ i,VTerm (eval (ts i) v)) (hU : ∀ i,VTerm (eval (us i) v))
    (ht : VTerm (eval t v)) (hu : VTerm (eval u v))
    (hargs : ∀ i,eval (ts i) v=eval (us i) v) (hres : eval t v=eval u v)
    (hO : eval o v=eval o' v) :
    eval (graphTemplate p o ts t) v=eval (graphTemplate p o' us u) v := by
  apply canonicalFormulaEq (graphTemplateValid _ _ _ _ _ hT ht) (graphTemplateValid _ _ _ _ _ hU hu)
  rw [graphTemplateRaw _ _ _ _ _ (Z:M),graphTemplateRaw _ _ _ _ _ (Z:M),hO,hres]
  have e : (fun i=>G (eval (ts i) v))=(fun i=>G (eval (us i) v)) := funext (fun i=>congrArg G (hargs i))
  rw [e]

theorem graphConjCodeValid (fs : List (PR k)) (v : Fin k→M) (h : ∀ f∈fs,VForm (eval f v)) :
    VForm (eval (graphConjCode fs) v) := by
  induction fs with
  | nil=>exact validEq _ _ v (validZero _) (validZero _)
  | cons f fs ih=>
    cases fs with
    | nil=>exact h f (by simp)
    | cons g gs=>exact andCodeValid _ _ v (h f (by simp)) (ih (fun x hx=>h x (List.mem_cons_of_mem _ hx)))

def graphConjProof : List (PR k×PR k)→PR k
  | []=>eqReflProof mkZero
  | [f]=>f.2
  | f::fs=>
    let p:=f.1
    let q:=graphConjCode (fs.map Prod.fst)
    mpProof q (mkAnd p q)
      (mpProof p (mkImp q (mkAnd p q)) (andIntroProof p q) f.2)
      (graphConjProof fs)

theorem graphConjProofValid (fs : List (PR k×PR k)) (v : Fin k→M)
    (h : ∀ f∈fs,VProof (eval f.2 v) (eval f.1 v)) :
    VProof (eval (graphConjProof fs) v) (eval (graphConjCode (fs.map Prod.fst)) v) := by
  induction fs with
  | nil=>exact eqReflProofValid _ v (validZero _)
  | cons f fs ih=>
    cases fs with
    | nil=>exact h f (by simp)
    | cons g gs=>
      let p:=f.1
      let q:=graphConjCode ((g::gs).map Prod.fst)
      have hp' := h f (by simp)
      have hq' := ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))
      have hp := (proofRead hp').2.2
      have hq := (proofRead hq').2.2
      have hpq := andCodeValid p q v hp hq
      exact mpProofValid q (mkAnd p q) _ _ v
        (mpProofValid p _ _ _ v (andIntroValid p q v hp hq) hp' (validImp _ _ v hq hpq))
        hq' hpq

#print axioms graphTemplateCongr
#print axioms graphConjProofValid
end PALogic.Schematic.Numeric
