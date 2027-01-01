import OrdinalAnalysisAdaptersPAClockReflection436.AtomSourceProof
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric PALogic.PRRepresentation
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open L2Logic.DirectGraph
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

theorem atomNativeExact (l neg:Bool)(a b:PR k)(v:Fin k→M)
    (ha:at1 termHeightPR (eval a v)≠Z)(hb:at1 termHeightPR (eval b v)≠Z):
    eval (atomNativeTemplate l neg (canonT a) (canonT b)) v=
      eval (canonF (PR.comp (atomCtorPR l neg) (args2 a b))) v := by
  have hA:VTerm (eval (canonT a) v):=by rw [canonTE];exact (canonTValid _).mpr ha
  have hB:VTerm (eval (canonT b) v):=by rw [canonTE];exact (canonTValid _).mpr hb
  have hv:=atomNativeValid l neg (canonT a) (canonT b) v hA hB
  apply canonicalFormulaEq hv
  · rw [canonFE]
    apply (canonFValid _).mpr
    cases l <;> cases neg <;> unfold atomCtorPR atomRaw
    all_goals simp only [ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false,Equations.comp,pairE,constE,Equations.proj,args2,Fin.cases_zero,Fin.cases_succ]
    all_goals try change at1 formHeightPR (pairN _ (pairN (eval a v) (eval b v)))≠Z
    all_goals first
      | rw [formAtom _ _ 0 (Or.inl rfl),bPos];exact ⟨ha,hb⟩
      | rw [formAtom _ _ 1 (Or.inr rfl),bPos];exact ⟨ha,hb⟩
      | rw [formNeg,formAtom _ _ 0 (Or.inl rfl),uPos,bPos];exact ⟨ha,hb⟩
      | rw [formNeg,formAtom _ _ 1 (Or.inr rfl),uPos,bPos];exact ⟨ha,hb⟩
  · cases l <;> cases neg <;> unfold atomNativeTemplate atomCtorPR atomRaw
    all_goals simp only [Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,rawNeg,rawEq,rawLt,canonTE,canonFE,sndPair,Equations.comp,pairE,constE,Equations.proj,args2,Fin.cases_zero,Fin.cases_succ]
    all_goals rfl
#print axioms atomNativeExact
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
