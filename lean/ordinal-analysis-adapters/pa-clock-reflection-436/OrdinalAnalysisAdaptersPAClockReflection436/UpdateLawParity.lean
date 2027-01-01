import OrdinalAnalysisAdaptersPAClockReflection436.DirectUpdateSource
import OrdinalAnalysisAdaptersPAClockReflection436.FormulaSourceSyntax
import OrdinalAnalysisAdaptersPAClockReflection436.SourceBinaryLogic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open L2Logic.DirectGraph
open Aperture.Graded.ArrowFloor.Candidate
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M] {k:Nat}
attribute [local irreducible] graphTemplate mkImp

theorem updateHitLawParity (o x u e e':PR k):
    template o updateHitDirectBody (args4 (numeralAt x) u e e')=
      mkImp (updateGraph o x u e e') (lookupGraph o x e' u) := by
  simp only [updateHitDirectBody,updateDirect,lookupDirect,updateGraph,lookupGraph,threeG,twoG,template,argTemplate,args4,args3,args2]
  congr 1 <;> congr 1 <;> congr 1
  all_goals try (congr 1 <;> congr 1 <;> congr 1)
  all_goals
    funext j
    obtain ⟨j,hj⟩:=j
    have hh:j=0∨j=1∨j=2:=by omega
    rcases hh with rfl|rfl|rfl
    all_goals first | rfl | omega

def differenceFormula (o i x:PR k):PR k:=
  graphTemplate differentPR o (args2 (numeralAt i) (numeralAt x)) (mkSucc mkZero)

theorem updateMissLawParity (o i x u e e' z:PR k):
    template o updateMissFlagBody (args6 (numeralAt i) (numeralAt x) u e e' z)=
      mkImp (mkAnd (differenceFormula o i x) (mkAnd (updateGraph o x u e e') (lookupGraph o i e z)))
        (lookupGraph o i e' z) := by
  simp only [updateMissFlagBody,updateDirect,lookupDirect,updateGraph,lookupGraph,threeG,twoG,
    differenceFormula,template,andG,argTemplate,args6,args3,args2,mkAnd]
  congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1
  all_goals try (congr 1 <;> congr 1 <;> congr 1)
  all_goals
    funext j
    obtain ⟨j,hj⟩:=j
    have hh:j=0∨j=1∨j=2:=by omega
    rcases hh with rfl|rfl|rfl
    all_goals first | rfl | omega

theorem differenceFormulaValid (o i x:PR k)(v:Fin k→M):
    VForm (eval (differenceFormula o i x) v):=
  graphTemplateValid _ _ _ _ _ (fun j=>Fin.cases (numeralAtValid _ _) (fun _=>numeralAtValid _ _) j)
    (validSucc _ _ (validZero _))

theorem differenceProofValid (d:GraphProofData differentPR)(o i x:PR k)(v:Fin k→M)
    (hd:d.Valid)(hb:d.Bounded (eval o v))(hne:eval i v≠eval x v):
    VProof (eval (d.compile k o (args2 i x)) v) (eval (differenceFormula o i x) v):=by
  have h:=d.compileValid hd k o (args2 i x) v hb
  have eq:eval (graphValueCode differentPR o (args2 i x)) v=eval (differenceFormula o i x) v:=by
    unfold graphValueCode graphNumeral differenceFormula
    apply graphTemplateCongr _ _ _ _ _ _ _ _ (fun _=>numeralAtValid _ _) (fun j=>Fin.cases (numeralAtValid _ _) (fun _=>numeralAtValid _ _) j)
      (numeralAtValid _ _) (validSucc _ _ (validZero _))
    · intro j;exact Fin.cases rfl (fun _=>rfl) j
    · apply canonicalTermEq (numeralAtValid _ _) (validSucc _ _ (validZero _))
      rw [numeralAtRaw,Equations.comp,rawSucc,rawZero]
      have e:(fun j=>eval (args2 i x j) v)=push (eval i v) (push (eval x v) Fin.elim0):=by funext j;refine Fin.cases rfl (fun q=>Fin.cases rfl (fun z=>z.elim0) q) j
      rw [e]
      change at1 numeralRaw (at2 differentPR (eval i v) (eval x v))=_
      rw [(differentExact _ _).mpr hne];change at1 numeralRaw (S Z)=_;rw [numeralRawSucc,numeralRawZero]
    · rfl
  rw [eq] at h
  exact h
#print axioms updateHitLawParity
#print axioms updateMissLawParity
#print axioms differenceProofValid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
