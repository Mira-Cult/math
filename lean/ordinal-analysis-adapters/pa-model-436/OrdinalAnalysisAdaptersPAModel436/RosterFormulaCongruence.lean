import OrdinalAnalysisAdaptersPAModel436.AgreementRosterProof
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax.Model PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]

/-- The actual conjunction printer depends only on the formula fields,
not on proof certificates, context code, or discarded payloads. -/
theorem rosterFormulaCongr (g g' rows rows' n:M)
    (h:∀i,i<ₚn→F (at2 wordGetDPR i rows)=F (at2 wordGetDPR i rows')):
    rosterFormula g rows n=rosterFormula g' rows' n := by
  have all:∀m:M,m≤ₚn→rosterFormula g rows m=rosterFormula g' rows' m:=by
    apply Aperture.PRA.Model.induction (fun m=>m≤ₚn→rosterFormula g rows m=rosterFormula g' rows' m)
      (by unfold rosterFormula LEq;pra_matrix)
    · intro _
      unfold rosterFormula at2 rosterCompile rosterBase
      rw [Equations.recZ,Equations.recZ,pairE,pairE,fstPair,fstPair]
      simp only [mkEq,canonFE,eq,binModel,rawModel,mkZero,canonTE,taggedModel,zero,Equations.zero,sndPair]
    · intro m hm hn
      rw [rosterFormulaSucc,rosterFormulaSucc,hm (leTrans (leStep m) hn),h m hn]
  exact all n (leR n)
#print axioms rosterFormulaCongr
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
