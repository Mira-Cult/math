import OrdinalAnalysisAdaptersPAClockReflection436.DirectQuantifierRename
import OrdinalAnalysisAdaptersPAClockReflection436.DirectUpdateSource
import OrdinalAnalysisAdaptersPAClockReflection436.DirectReceiptLaws
import OrdinalAnalysisAdaptersPAClockReflection436.SourceWitnessFormula
import OrdinalAnalysisAdaptersPAClockReflection436.FormulaSourceSyntax
import OrdinalAnalysisAdaptersPAClockReflection436.SourceFreeSupport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax (formHeightPR)
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open L2Logic.DirectGraph
open Aperture.Graded.ArrowFloor.Candidate (args3)
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}
attribute [local irreducible] graphTemplate mkImp

def exCtorPR:PR 2:=exRaw (.proj 0) (.proj 1)
theorem exCtorRead (x q:PR k)(v:Fin k→M):
    eval (PR.comp exCtorPR (args2 x q)) v=exRawM (eval x v) (eval q v):=by
  simp only [exCtorPR,exRaw,exRawM,Equations.comp,pairE,constE,Equations.proj,args2,Fin.cases_zero,Fin.cases_succ];rfl

def exReceiptInner:GraphMacro 6:=
  andG (updateDirect (.var 2) (.var 1) (.var 4) (.var 0))
    (rawDirect true (.var 3) (.var 0))
def exReceiptMiddle:GraphMacro 5:=exG exReceiptInner
def exReceiptOuter:GraphMacro 4:=exG exReceiptMiddle

def exOuterArgs (x q e f:PR k):Fin 4→PR k:=args4 (numeralAt x) (numeralAt q) e (numeralAt f)
def exMiddleArgs (x q e f:PR k):Fin 5→PR k:=Fin.cases (mkVar x) (exOuterArgs x q e f)

theorem exReceiptInnerParity (o x q e f u:PR k):
    template o exReceiptInner (Fin.cases u (exMiddleArgs x q e f))=
      mkAnd (updateGraph o x (mkVar x) e u) (rawWitnessCode true o q u):=by
  simp only [exReceiptInner,exOuterArgs,exMiddleArgs,template,updateDirect,updateGraph,lookupDirect,
    rawWitnessCode,rawDirect,threeG,twoG,andG,exG,oneG,args4,args3,args2,argTemplate,mkAnd]
  congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1
  all_goals try (congr 1 <;> congr 1 <;> congr 1)
  all_goals
    funext j
    obtain ⟨j,hj⟩:=j
    have hh:j=0∨j=1∨j=2:=by omega
    rcases hh with rfl|rfl|rfl
    all_goals first | rfl | omega

theorem exReceiptLawParity (o x q e f:PR k):
    template o exDirectBody (exOuterArgs x q e f)=
      mkImp (mkAnd (graphNumeral exCtorPR o (args2 x q) f) (template o exReceiptOuter (exOuterArgs x q e f)))
        (rawWitnessCode true o f e):=by
  have e:exDirectBody=GraphMacro.imp
      (andG (twoG exCtorPR (.var 0) (.var 1) (.var 3)) exReceiptOuter) (rawDirect true (.var 3) (.var 2)):=rfl
  rw [e]
  simp only [template,andG,twoG,graphNumeral,exOuterArgs,rawWitnessCode,argTemplate,args4,args2,mkAnd]
  congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1
  all_goals try (congr 1 <;> congr 1)
  all_goals
    funext j
    obtain ⟨j,hj⟩:=j
    have hh:j=0∨j=1:=by omega
    rcases hh with rfl|rfl
    all_goals first | rfl | omega

theorem nativeExExact (x q:PR k)(v:Fin k→M)(hq:at1 formHeightPR (eval q v)≠Z):
    eval (mkEx x (canonF q)) v=eval (canonF (PR.comp exCtorPR (args2 x q))) v:=by
  have hq':VForm (eval (canonF q) v):=by rw [canonFE];exact (canonFValid _).mpr hq
  apply canonicalFormulaEq (validEx x _ v hq')
  · rw [canonFE,exCtorRead]
    apply (canonFValid _).mpr
    unfold exRawM
    rw [formNeg,formAll,formNeg,uPos,uPos,uPos]
    exact hq
  · unfold mkEx
    rw [rawNeg,rawAll,rawNeg,canonFE,canonFE,sndPair,sndPair,exCtorRead]
    rfl

def updateTotalInner:GraphMacro 4:=updateDirect (.var 1) (.var 2) (.var 3) (.var 0)
theorem updateTotalInnerParity (o x u e e':PR k):
    template o updateTotalInner (Fin.cases e' (args3 (numeralAt x) u e))=
      updateGraph o x u e e':=by
  simp only [updateTotalInner,updateDirect,updateGraph,threeG,template,argTemplate,args3]
  congr 1
  funext j
  obtain ⟨j,hj⟩:=j
  have hh:j=0∨j=1∨j=2:=by omega
  rcases hh with rfl|rfl|rfl <;> rfl
#print axioms exReceiptInnerParity
#print axioms exReceiptLawParity
#print axioms nativeExExact
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
