import OrdinalAnalysisAdaptersPAClockReflection436.MaskedExistsSource
import OrdinalAnalysisAdaptersPAClockReflection436.NativeBoundedLogic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Candidate (args3)
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax (varPR formHeightPR termHeightPR)
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open L2Logic.DirectGraph
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}
attribute [local irreducible] graphTemplate mkImp

def allCtorPR:PR 3:=allRaw (.proj 0) (.proj 1) (.proj 2)
theorem allCtorRead (x b q:PR k)(v:Fin k→M):
    eval (PR.comp allCtorPR (args3 x b q)) v=allRawM (eval x v) (eval b v) (eval q v):=by
  simp only [allCtorPR,allRaw,allRawM,Equations.comp,pairE,constE,Equations.proj,Equations.zero,args3,
    Aperture.Graded.ArrowFloor.Candidate.args2,Fin.cases_zero,Fin.cases_succ];rfl

def allReceiptInner:GraphMacro 8:=
  andG (updateDirect (.var 2) (.var 1) (.var 5) (.var 0))
    (rawDirect true (.var 4) (.var 0))
def allReceiptEx:GraphMacro 7:=exG allReceiptInner
def allReceiptBody:GraphMacro 7:=.imp (ltG (.var 0) (.var 5)) allReceiptEx
def allReceiptUniversal:GraphMacro 6:=.all allReceiptBody

def allOuterArgs (x b q e f:PR k):Fin 6→PR k:=
  args6 (numeralAt x) (numeralAt b) (numeralAt q) e (canonT b) (numeralAt f)
def allMiddleArgs (x b q e f:PR k):Fin 7→PR k:=Fin.cases (mkVar x) (allOuterArgs x b q e f)
theorem allReceiptInnerParity (o x b q e f u:PR k):
    template o allReceiptInner (Fin.cases u (allMiddleArgs x b q e f))=
      mkAnd (updateGraph o x (mkVar x) e u) (rawWitnessCode true o q u):=by
  simp only [allReceiptInner,allOuterArgs,allMiddleArgs,template,updateDirect,updateGraph,
    rawWitnessCode,rawDirect,threeG,twoG,andG,exG,oneG,args6,args3,args2,argTemplate,mkAnd]
  congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1
  all_goals try (congr 1 <;> congr 1 <;> congr 1)
  all_goals funext j;obtain ⟨j,hj⟩:=j;have hh:j=0∨j=1∨j=2:=by omega
            rcases hh with rfl|rfl|rfl <;> first | rfl | omega

theorem allReceiptBodyParity (o x b q e f:PR k):
    template o allReceiptBody (allMiddleArgs x b q e f)=
      mkImp (atomTruthCode true false o (mkVar x) (canonT b)) (template o allReceiptEx (allMiddleArgs x b q e f)):=by
  simp only [allReceiptBody,allMiddleArgs,allOuterArgs,template,atomTruthCode,atomTruthG,
    Bool.true_eq_false,ite_true,ite_false,ltG,template,twoG,argTemplate,args2,args6]
  congr 1 <;> congr 1
  all_goals funext j;obtain ⟨j,hj⟩:=j;have hh:j=0∨j=1:=by omega
            rcases hh with rfl|rfl <;> first | rfl | omega

def boundFreshFormula (o b x:PR k):PR k:=
  graphTemplate varPR o (args2 (numeralAt b) (numeralAt x)) mkZero

def allAnte (o x b q e f:PR k):List (PR k):=
  [graphNumeral allCtorPR o (args3 x b q) f,heightFormula o b,boundFreshFormula o b x,
    termGraph o b e (canonT b),rawWitnessCode false o q mkZero,template o allReceiptUniversal (allOuterArgs x b q e f)]

theorem allReceiptLawParity (o x b q e f:PR k):
    template o allDirectBody (allOuterArgs x b q e f)=
      mkImp (graphConjCode (allAnte o x b q e f)) (rawWitnessCode true o f e):=by
  have e:allDirectBody=.imp
      (andG (threeG allCtorPR (.var 0) (.var 1) (.var 2) (.var 5))
        (andG (positiveHeightG (.var 1)) (andG (twoG varPR (.var 1) (.var 0) .zero)
          (andG (termDirect (.var 1) (.var 3) (.var 4)) (andG (rawDirect false (.var 2) .zero) allReceiptUniversal)))))
      (rawDirect true (.var 5) (.var 3)):=rfl
  rw [e]
  simp only [allAnte,graphConjCode,template,andG,threeG,twoG,oneG,heightFormula,heightFlagPR,boundFreshFormula,
    graphNumeral,positiveHeightG,termGraph,termDirect,rawWitnessCode,rawDirect,exG,argTemplate,allOuterArgs,args6,args3,args2,mkAnd]
  congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1
  all_goals try (congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1)
  all_goals try (congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> congr 1)
  all_goals funext j;obtain ⟨j,hj⟩:=j;have hh:j=0∨j=1∨j=2:=by omega
            rcases hh with rfl|rfl|rfl <;> first | rfl | omega

def nativeBounded (x b q:PR k):PR k:=mkAll x (mkImp (mkLt (mkVar x) (canonT b)) (canonF q))
theorem nativeBoundedExact (x b q:PR k)(v:Fin k→M)
    (hb:at1 termHeightPR (eval b v)≠Z)(hq:at1 formHeightPR (eval q v)≠Z):
    eval (nativeBounded x b q) v=eval (canonF (PR.comp allCtorPR (args3 x b q))) v:=by
  have hb':VTerm (eval (canonT b) v):=by rw [canonTE];exact (canonTValid _).mpr hb
  have hq':VForm (eval (canonF q) v):=by rw [canonFE];exact (canonFValid _).mpr hq
  apply canonicalFormulaEq (validAll _ _ _ (validImp _ _ _ (validLt _ _ _ (validVar _ _) hb') hq'))
  · rw [canonFE,allCtorRead]
    apply (canonFValid _).mpr
    unfold allRawM
    rw [formAll,formImp,formAtom _ _ 1 (Or.inr rfl),uPos,bPos,bPos,termVar]
    exact ⟨⟨Equations.nz _,hb⟩,hq⟩
  · skip
    rw [rawAll,rawImp,rawLt,rawVar,canonFE,canonTE,canonFE,sndPair,sndPair,sndPair,allCtorRead]
    rfl
#print axioms nativeBoundedExact
#print axioms allReceiptLawParity
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
