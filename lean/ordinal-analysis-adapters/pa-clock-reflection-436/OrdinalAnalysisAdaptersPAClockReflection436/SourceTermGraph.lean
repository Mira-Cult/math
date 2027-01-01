import OrdinalAnalysisAdaptersPAClockReflection436.SourceAgreement
import OrdinalAnalysisAdaptersPASchematic436.GraphArithmeticParity
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

/-- Graph of the actual raw term-code evaluation, with its numerical
syntax code as a numeral and arbitrary literal source result term. -/
def termGraph (o t e u:PR k):PR k :=
  graphTemplate termEvalPR o (Fin.cases (numeralAt t) (fun _=>e)) u
theorem termGraphValid (o t e u:PR k)(v:Fin k→M)
    (he:VTerm (eval e v))(hu:VTerm (eval u v)):
    VForm (eval (termGraph o t e u) v):=by
  unfold termGraph
  apply graphTemplateValid
  · intro j;refine Fin.cases ?_ (fun q=>?_) j
    · exact numeralAtValid t v
    · exact he
  · exact hu

/-- The goal type for each row of the numerical source-term compiler.
The actual output expression is the original raw term, canonically
height-encoded. No evaluation of that expression occurs in its printer. -/
def termSourceGoal (o t e g:PR k):PR k:=mkImp g (termGraph o t e (canonT t))

theorem termSourceGoalValid (o t e g:PR k)(v:Fin k→M)
    (he:VTerm (eval e v))(ht:VTerm (eval (canonT t) v))(hg:VForm (eval g v)):
    VForm (eval (termSourceGoal o t e g) v):=
  validImp _ _ v hg (termGraphValid _ _ _ _ v he ht)

theorem termGraphCongr (o o' t t' e e' u u':PR k)(v:Fin k→M)
    (he:VTerm (eval e v))(he':VTerm (eval e' v))
    (hu:VTerm (eval u v))(hu':VTerm (eval u' v))
    (hO:eval o v=eval o' v)(ht:eval t v=eval t' v)
    (hE:eval e v=eval e' v)(hU:eval u v=eval u' v):
    eval (termGraph o t e u) v=eval (termGraph o' t' e' u') v := by
  unfold termGraph
  apply graphTemplateCongr
  · intro i;refine Fin.cases (numeralAtValid _ _) (fun _=>he) i
  · intro i;refine Fin.cases (numeralAtValid _ _) (fun _=>he') i
  · exact hu
  · exact hu'
  · intro i
    refine Fin.cases ?_ (fun _=>hE) i
    simp only [Fin.cases_zero]
    unfold numeralAt
    rw [oneE,oneE,ht]
  · exact hU
  · exact hO

/-- Generic application of a closed fixed law to two context proofs.
Both instantiated formula codes and proof codes are literal. -/
def ctxLaw2 (g p q r cp cq law:PR k):PR k:=
  ctxMP g (mkAnd p q) r (weakenCode g (mkImp (mkAnd p q) r) law)
    (ctxAndProof g p q cp cq)
theorem ctxLaw2Valid (g p q r cp cq law:PR k)(v:Fin k→M)
    (hg:VForm (eval g v))(hp:VForm (eval p v))(hq:VForm (eval q v))(hr:VForm (eval r v))
    (hP:VProof (eval cp v) (eval (mkImp g p) v))(hQ:VProof (eval cq v) (eval (mkImp g q) v))
    (hL:VProof (eval law v) (eval (mkImp (mkAnd p q) r) v)):
    VProof (eval (ctxLaw2 g p q r cp cq law) v) (eval (mkImp g r) v):=
  ctxMPValid _ _ _ _ _ v hg (andCodeValid _ _ v hp hq) hr
    (weakenValid _ _ _ v hg (validImp _ _ v (andCodeValid _ _ v hp hq) hr) hL)
    (ctxAndValid _ _ _ _ _ v hg hp hq hP hQ)

def ctxLaw1 (g p r cp law:PR k):PR k:=
  ctxMP g p r (weakenCode g (mkImp p r) law) cp
theorem ctxLaw1Valid (g p r cp law:PR k)(v:Fin k→M)
    (hg:VForm (eval g v))(hp:VForm (eval p v))(hr:VForm (eval r v))
    (hP:VProof (eval cp v) (eval (mkImp g p) v))
    (hL:VProof (eval law v) (eval (mkImp p r) v)):
    VProof (eval (ctxLaw1 g p r cp law) v) (eval (mkImp g r) v):=
  ctxMPValid _ _ _ _ _ v hg hp hr (weakenValid _ _ _ v hg (validImp _ _ v hp hr) hL) hP
#print axioms ctxLaw2Valid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
