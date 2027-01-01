import OrdinalAnalysisAdaptersPAModel436.PATermInstantiation
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

/-- Literal top-binder substitution of an arbitrary actual term-code
expression, not limited to numerals. -/
def instTopTermForm (f t:PR k):PR k := instTermForm (topName f) (topBody f) t
def instTopTermProof (c f t:PR k):PR k := instTermProof (topName f) (topBody f) c t

theorem instTopTermValid (c f t:PR k)(v:Fin k→M)
    (hc:VProof (eval c v) (eval f v))(ht:VTerm (eval t v))
    (tag:F (G (eval f v))=lit 5)
    (hs:at2 safePR (G (eval (topBody f) v)) (pairN (eval (topName f) v) (G (eval t v)))≠Z) :
    VProof (eval (instTopTermProof c f t) v) (eval (instTopTermForm f t) v) := by
  have hf:=(proofRead hc).2.2
  apply instTermValid _ _ _ _ v (topBodyValid f v hf tag) ht
  · rw [topRecombine f v hf tag];exact hc
  · exact hs

def termSpecialize (ts:List (PR k))(c f:PR k):PR k×PR k :=
  match ts with
  | []=>(c,f)
  | t::more=>termSpecialize more (instTopTermProof c f t) (instTopTermForm f t)

/-- Each guard is the actual dynamic term-validity and capture safety test
for the original formula read at that specialization step. -/
def TermChainSafe (v:Fin k→M)(f:PR k):List (PR k)→Prop
  | []=>True
  | t::more=>VTerm (eval t v) ∧
    at2 safePR (G (eval (topBody f) v)) (pairN (eval (topName f) v) (G (eval t v)))≠Z ∧
    TermChainSafe v (instTopTermForm f t) more

theorem instTopTermRaw (f t : PR k) (v : Fin k→M) :
    G (eval (instTopTermForm f t) v)=
      at2 formSubPR (G (G (G (eval f v)))) (pairN (F (G (G (eval f v)))) (G (eval t v))) := by
  rw [instTopTermForm,instTermForm,rawSubst,topBodyRaw,topNameEval]

theorem termSpecializeValid (ts:List (PR k))(c f:PR k)(v:Fin k→M)
    (hc:VProof (eval c v) (eval f v))
    (pref:AllPrefix ts.length (G (eval f v)))(safe:TermChainSafe v f ts) :
    VProof (eval (termSpecialize ts c f).1 v) (eval (termSpecialize ts c f).2 v) := by
  induction ts generalizing c f with
  | nil=>exact hc
  | cons t more ih =>
    obtain ⟨htag,hp⟩:=pref
    obtain ⟨ht,hs,hr⟩:=safe
    apply ih _ _ (instTopTermValid c f t v hc ht htag hs) _ hr
    rw [instTopTermRaw]
    exact allPrefixSub _ _ _ _ hp
#print axioms termSpecializeValid
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
