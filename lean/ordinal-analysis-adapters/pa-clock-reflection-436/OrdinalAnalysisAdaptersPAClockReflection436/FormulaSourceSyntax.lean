import OrdinalAnalysisAdaptersPAClockReflection436.SourceWitnessFormula
import OrdinalAnalysisAdaptersPAClockReflection436.TermCourse
import OrdinalAnalysisAdaptersPAClockReflection436.DirectAtomParity
import OrdinalAnalysisAdaptersPASchematic436.ContextProofBuilder
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric PALogic.PRRepresentation
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open L2Logic.DirectGraph
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}
attribute [local irreducible] graphTemplate mkImp

def formulaSourceGoal (o f e n:PR k):PR k:=
  mkImp (agreementContext o e n) (mkImp (canonF f) (rawWitnessCode true o f e))

def atomCtorPR (l neg:Bool):PR 2:=atomRaw l neg (.proj 0) (.proj 1)
def heightFlagPR : PR 1:=ltIf .zero (one termHeightPR (.proj 0)) (constant 1) (constant 0)
def heightFormula (o t:PR k):PR k:=
  graphTemplate heightFlagPR o (fun _=>numeralAt t) (mkSucc mkZero)

def atomTruthCode (l neg:Bool)(o u w:PR k):PR k:=
  template o (atomTruthG (n:=2) l neg (.var 0) (.var 1)) (args2 u w)

theorem atomBridgeClosed (l neg:Bool):
    (L2Logic.L2.ofPA (atomGraphBridgeLaw l neg)).freeNumVars=[] := by
  unfold atomGraphBridgeLaw
  apply finiteCloseClosed
  intro i hi
  unfold atomGraphBridgeBody at hi
  simp only [PALogic.Spec.PA.Form.freeVars,List.mem_append] at hi
  rcases hi with h|h
  · cases l <;> cases neg <;> simp [atomNative,PALogic.Spec.PA.Form.freeVars,PALogic.Spec.PA.Term.vars] at h <;> omega
  · unfold atomGraphBody at h
    obtain ⟨j,hj⟩:=graphMacroScope _ (fun i=>.var i.val) i (by rw [←eraseExact, L2Logic.ofPA_freeNumVars];exact h)
    simp [PALogic.Spec.PA.Term.vars] at hj
    rw [hj];exact j.isLt

theorem atomPositionalDerives (l neg:Bool):PALogic.Spec.PA.Derives (positionalLaw (atomDirectBody l neg)):=
  positionalFromClosed _ (fun _ _ _ _ _=>atomDirectValid l neg)

def args6 (a b c d e f:PR k):Fin 6→PR k:=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (Fin.cases e (fun _=>f)))))

def atomAnte (l neg:Bool)(o a b e u w f:PR k):List (PR k):=
  [graphNumeral (atomCtorPR l neg) o (args2 a b) f,heightFormula o a,heightFormula o b,
   termGraph o a e u,termGraph o b e w,atomTruthCode l neg o u w]

theorem atomLawParity (l neg:Bool)(o a b e u w f:PR k):
    template o (atomDirectBody l neg) (args6 (numeralAt a) (numeralAt b) e u w (numeralAt f))=
      mkImp (graphConjCode (atomAnte l neg o a b e u w f)) (rawWitnessCode true o f e) := by
  -- Decompose the actual macro, keeping expensive compiled graph formulas opaque.
  simp only [atomDirectBody,atomAnte,graphConjCode,template,andG,oneG,twoG,termDirect,positiveHeightG,atomTruthCode,
    atomCtorPR,heightFormula,heightFlagPR,termGraph,graphNumeral,args2,args6,argTemplate,rawWitnessCode,rawDirect,exG,mkAnd]
  cases l <;> cases neg <;>
    simp only [atomTruthG,ltG,eqG,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false,template,oneG,twoG,argTemplate]
  all_goals
    congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1
  all_goals try (congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1)
  all_goals try (congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1)
  all_goals funext j;refine Fin.cases ?_ (fun q=>?_) j <;> first | rfl | exact q.elim0 | exact Fin.cases rfl (fun z=>z.elim0) q
#print axioms atomLawParity
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
