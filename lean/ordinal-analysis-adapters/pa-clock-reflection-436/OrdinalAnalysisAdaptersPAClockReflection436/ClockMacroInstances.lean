import OrdinalAnalysisAdaptersPAClockReflection436.ClockMacroReadback

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace OrdinalAnalysis.PAReflection.Source
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Schematic.Numeric
open L2Logic.PredicateMacro
open BeeperPA.Ordinal.Coding.Model.Canonical
open Aperture.PRA.LiteralDiagonal.Model.Final
open OrdinalAnalysis.PAReflection.Reverse
open PALogic.PRRepresentation
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M] {k : Nat}

def baseSource := compile base Fin.elim0
abbrev baseTemplateM (a : M) := rawForm (va a) baseSource

theorem baseRaw (a : M) : G (at1 (baseForm (.proj 0)) a)=baseTemplateM a := by
  unfold baseForm at1
  rw [oneE,Equations.proj];rfl

theorem baseNorm (a o : M) (ha : VForm a) (hA : G a<ₚo) (ht : baseTemplateM a<ₚo) :
    at2 logicalAlphaRawPR (G (at1 (baseForm (.proj 0)) a)) o=
      macroNorm (macroPred (predNorm o a)) (at1 logicalSizePR (predNorm o a)) o ti (fun _=>numTerm Z) := by
  rw [baseRaw,schemaNormInitial (va a) ha o hA baseSource ht]
  unfold baseSource
  rw [macroNormCompile,BeeperPA.Ordinal.Coding.Model.Canonical.base,macroNormSubst]
  apply congrArg (macroNorm _ _ o ti)
  funext i
  rw [Arg.rawTerm];exact (numeralRawZero (M:=M)).symm

def emptyBinder : Nat := bound (Fin.elim0 : Fin 0→NTerm) .zero
def bodyArgs : Fin 1→NTerm := Fin.cases (.var emptyBinder) Fin.elim0
def macroBodySource (r : Macro 1) := compile r bodyArgs
def macroAllSource (r : Macro 1) := compile (.all r) Fin.elim0
def macroAllCode (r : Macro 1) (a : PR k) : PR k := one (formula (macroAllSource r)) a
def macroInstCode (r : Macro 1) (n a : PR k) : PR k := instTopForm (macroAllCode r a) n
abbrev macroAllM (r : Macro 1) (a : M) := rawForm (va a) (macroAllSource r)
abbrev macroBodyM (r : Macro 1) (a : M) := rawForm (va a) (macroBodySource r)

theorem macroAllRaw (r : Macro 1) (a : M) :
    macroAllM r a=pairN (lit 5) (pairN (varName (va a) emptyBinder) (macroBodyM r a)) := by
  change rawForm (va a) (.all0 emptyBinder (macroBodySource r))=_
  rw [formRawAll]

theorem macroInstRaw (r : Macro 1) (n a : M) :
    G (at2 (macroInstCode r (.proj 0) (.proj 1)) n a) =
      at2 formSubPR (macroBodyM r a) (pairN (varName (va a) emptyBinder) (numTerm n)) := by
  unfold macroInstCode at2
  rw [instTopRaw,macroAllCode,oneE,Equations.proj,Equations.proj]
  change at2 formSubPR (G (G (macroAllM r a))) (pairN (F (G (macroAllM r a))) (numTerm n))=_
  rw [macroAllRaw,sndPair,sndPair,fstPair]
  rfl

theorem macroInstNorm (r : Macro 1) (n a o : M) (ha : VForm a)
    (hA : G a<ₚo) (ht : macroAllM r a<ₚo) :
    at2 logicalAlphaRawPR (G (at2 (macroInstCode r (.proj 0) (.proj 1)) n a)) o =
      macroNorm (macroPred (predNorm o a)) (at1 logicalSizePR (predNorm o a)) o r (fun _=>numTerm n) := by
  rw [macroInstRaw]
  have hb : macroBodyM r a<ₚo := ltOfLELT (by rw [macroAllRaw];exact rightNestedLE _ _ _) ht
  have hx : varName (va a) emptyBinder<ₚo := ltOfLELT (by rw [macroAllRaw];exact leftNestedLE _ _ _) ht
  have h := schemaNormSpecialize (va a) ha o hA (macroBodySource r) hb emptyBinder hx (numTerm n)
    (by rw [numeralHeight];exact Equations.nz _)
    (by rw [safeNumeral _ _ _ ((vFormIff _).mp (formulaValid (va a) ha (macroBodySource r))).2];exact Equations.nz _)
  rw [h]
  unfold macroBodySource
  rw [macroNormCompile]
  apply congrArg (macroNorm _ _ o r)
  funext i
  refine Fin.cases ?_ (fun j=>j.elim0) i
  simp only [bodyArgs,Fin.cases_zero,PALogic.Schematic.Numeric.termEnv,envSet,ite_true]

def stepLeftMacro : Macro 1 := insert BeeperPA.Ordinal.Coding.Model.Canonical.jump ti (fun _=>.succ (v 0))
def stepRightMacro : Macro 1 := subst ti (fun _=>.succ (v 0))
def stepBodyMacro : Macro 1 := .imp stepLeftMacro stepRightMacro

def finalLeftMacro : Macro 1 := tiInput
def finalRightMacro : Macro 1 := halt
def finalBodyMacro : Macro 1 := .imp finalLeftMacro finalRightMacro

theorem stepInstEq (j a : M) :
    at2 (stepForm (.proj 0) (.proj 1)) j a=at2 (macroInstCode stepBodyMacro (.proj 0) (.proj 1)) j a := rfl

theorem macroInstImpRaw (r t : Macro 1) (n a : M) :
    G (at2 (macroInstCode (.imp r t) (.proj 0) (.proj 1)) n a)=
      pairN (lit 3) (pairN
        (at2 formSubPR (macroBodyM r a) (pairN (varName (va a) emptyBinder) (numTerm n)))
        (at2 formSubPR (macroBodyM t a) (pairN (varName (va a) emptyBinder) (numTerm n)))) := by
  rw [macroInstRaw]
  change at2 formSubPR (rawForm (va a) (.imp (macroBodySource r) (macroBodySource t))) _=_
  rw [formRawImp,subImp]

theorem stepTagExact (j a : M) :
    F (G (at2 (stepForm (.proj 0) (.proj 1)) j a))=lit 3 := by
  rw [stepInstEq]
  change F (G (at2 (macroInstCode (.imp stepLeftMacro stepRightMacro) (.proj 0) (.proj 1)) j a))=_
  rw [macroInstImpRaw,fstPair]

theorem stepPartsNorm (j a o : M) (ha : VForm a) (hA : G a<ₚo)
    (ht : macroAllM stepBodyMacro a<ₚo) :
    let P := macroPred (predNorm o a)
    let s := at1 logicalSizePR (predNorm o a)
    at2 logicalAlphaRawPR (G (at2 (impLeft (stepForm (.proj 0) (.proj 1))) j a)) o=
      macroNorm P s o stepLeftMacro (fun _=>numTerm j) ∧
    at2 logicalAlphaRawPR (G (at2 (impRight' (stepForm (.proj 0) (.proj 1))) j a)) o=
      macroNorm P s o stepRightMacro (fun _=>numTerm j) := by
  have h := macroInstNorm stepBodyMacro j a o ha hA ht
  rw [←stepInstEq] at h
  have raw := macroInstImpRaw stepLeftMacro stepRightMacro j a
  change G (at2 (macroInstCode stepBodyMacro (.proj 0) (.proj 1)) j a)=_ at raw
  rw [←stepInstEq] at raw
  rw [raw,logicalAlphaImp,stepBodyMacro,macroNorm] at h
  have hl := congrArg (fun z=>F (G z)) h
  have hr := congrArg (fun z=>G (G z)) h
  simp only [sndPair,fstPair] at hl hr
  constructor
  · unfold at2
    rw [impLeftEval,sndPair]
    change at2 logicalAlphaRawPR (F (G (G (at2 (stepForm (.proj 0) (.proj 1)) j a)))) o=_
    rw [raw,sndPair,fstPair];exact hl
  · unfold at2
    rw [impRightEval,sndPair]
    change at2 logicalAlphaRawPR (G (G (G (at2 (stepForm (.proj 0) (.proj 1)) j a)))) o=_
    rw [raw,sndPair,sndPair];exact hr

#print axioms baseNorm
#print axioms stepTagExact
#print axioms stepPartsNorm
end OrdinalAnalysis.PAReflection.Source
