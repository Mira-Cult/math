import OrdinalAnalysisAdaptersPAModel436.AgreementRosterProof
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]

/-- The actual model-length conjunction constructor commutes with
substitution through its row formula fields. No finite external
enumeration of the model's rows is used. -/
theorem rosterRawSubstitution (g rows rows' n x t:M)
    (h:∀i,i<ₚn→at2 formSubPR (G (F (at2 wordGetDPR i rows))) (pairN x t)=G (F (at2 wordGetDPR i rows'))):
    at2 formSubPR (G (rosterFormula g rows n)) (pairN x t)=G (rosterFormula g rows' n) := by
  have all:∀m:M,m≤ₚn→at2 formSubPR (G (rosterFormula g rows m)) (pairN x t)=G (rosterFormula g rows' m):=by
    apply Aperture.PRA.Model.induction (fun m=>m≤ₚn→at2 formSubPR (G (rosterFormula g rows m)) (pairN x t)=G (rosterFormula g rows' m)) (by unfold rosterFormula LEq;pra_matrix)
    · intro _
      unfold rosterFormula at2 rosterCompile rosterBase
      rw [Equations.recZ,pairE,fstPair,rawEq,rawZero]
      change at2 formSubPR (pairN (lit 0) (pairN (pairN (lit 1) Z) (pairN (lit 1) Z))) (pairN x t)=_
      rw [subAtom _ _ _ _ (Or.inl rfl),PALogic.Spec.PA.NumericSyntax.Model.subZero]
      rw [Equations.recZ,pairE,fstPair,rawEq,rawZero]
    · intro m ih hm
      rw [rosterFormulaSucc,rosterFormulaSucc]
      change at2 formSubPR (G (eval (mkAnd (.proj 0) (.proj 1)) (push (rosterFormula g rows m) (push (F (at2 wordGetDPR m rows)) Fin.elim0)))) (pairN x t)=G (eval (mkAnd (.proj 0) (.proj 1)) (push (rosterFormula g rows' m) (push (F (at2 wordGetDPR m rows')) Fin.elim0)))
      unfold mkAnd
      rw [rawNeg,subNeg,rawImp,subImp,rawNeg,subNeg,Equations.proj,Equations.proj]
      rw [rawNeg,rawImp,rawNeg,Equations.proj,Equations.proj]
      change pairN (lit 4) (pairN (lit 3) (pairN (at2 formSubPR (G (rosterFormula g rows m)) (pairN x t))
        (pairN (lit 4) (at2 formSubPR (G (F (at2 wordGetDPR m rows))) (pairN x t)))))=
        pairN (lit 4) (pairN (lit 3) (pairN (G (rosterFormula g rows' m)) (pairN (lit 4) (G (F (at2 wordGetDPR m rows'))))))
      rw [ih (leTrans (leStep m) hm),h m hm]
  exact all n (leR n)

theorem rosterSubstitutionSafe (g rows n x t:M)
    (h:∀i,i<ₚn→at2 safePR (G (F (at2 wordGetDPR i rows))) (pairN x t)≠Z):
    at2 safePR (G (rosterFormula g rows n)) (pairN x t)≠Z:=by
  have all:∀m:M,m≤ₚn→at2 safePR (G (rosterFormula g rows m)) (pairN x t)≠Z:=by
    apply Aperture.PRA.Model.induction (fun m=>m≤ₚn→at2 safePR (G (rosterFormula g rows m)) (pairN x t)≠Z) (by unfold rosterFormula LEq;pra_matrix)
    · intro _
      unfold rosterFormula at2 rosterCompile rosterBase
      rw [Equations.recZ,pairE,fstPair,rawEq,rawZero]
      change at2 safePR (pairN (lit 0) (pairN (pairN (lit 1) Z) (pairN (lit 1) Z))) (pairN x t)≠Z
      rw [safeAtom _ _ _ _ (Or.inl rfl)]
      exact Equations.nz _
    · intro m ih hm
      rw [rosterFormulaSucc]
      change at2 safePR (G (eval (mkAnd (.proj 0) (.proj 1)) (push (rosterFormula g rows m) (push (F (at2 wordGetDPR m rows)) Fin.elim0)))) (pairN x t)≠Z
      unfold mkAnd
      rw [rawNeg,safeNeg,rawImp,safeImp,rawNeg,safeNeg,Equations.proj,Equations.proj]
      change cond (at2 safePR (G (rosterFormula g rows m)) (pairN x t)) Z
        (at2 safePR (G (F (at2 wordGetDPR m rows))) (pairN x t))≠Z
      rw [condNZ (ih (leTrans (leStep m) hm))]
      exact h m hm
  exact all n (leR n)
#print axioms rosterRawSubstitution
#print axioms rosterSubstitutionSafe
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
