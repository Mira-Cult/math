import OrdinalAnalysisAdaptersPAClockReflection436.ClockMacroInstances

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
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]

abbrev dummyM (n : M) := at1 (dummy : PR 1) n

theorem finalRawEq (n : M) :
    G (at1 finalFormPR n)=G (at2 (macroInstCode finalBodyMacro (.proj 0) (.proj 1)) n (dummyM n)) := by
  unfold finalFormPR finalForm finalAll at1
  rw [instTopRaw,oneE,Equations.proj]
  change at2 formSubPR (G (G (macroAllM finalBodyMacro (dummyM n))))
    (pairN (F (G (macroAllM finalBodyMacro (dummyM n)))) (numTerm n))=_
  rw [macroAllRaw,sndPair,sndPair,fstPair,macroInstRaw]

theorem finalPartsNorm (n o : M) (hA : G (dummyM n)<ₚo)
    (ht : macroAllM finalBodyMacro (dummyM n)<ₚo) :
    let P := macroPred (predNorm o (dummyM n))
    let s := at1 logicalSizePR (predNorm o (dummyM n))
    at2 logicalAlphaRawPR (G (at1 finalLeftPR n)) o=
      macroNorm P s o finalLeftMacro (fun _=>numTerm n) ∧
    at2 logicalAlphaRawPR (G (at1 finalRightPR n)) o=
      macroNorm P s o finalRightMacro (fun _=>numTerm n) := by
  have h := macroInstNorm finalBodyMacro n (dummyM n) o (dummyValid (va n)) hA ht
  rw [←finalRawEq] at h
  have raw := macroInstImpRaw finalLeftMacro finalRightMacro n (dummyM n)
  change G (at2 (macroInstCode finalBodyMacro (.proj 0) (.proj 1)) n (dummyM n))=_ at raw
  rw [←finalRawEq] at raw
  rw [raw,logicalAlphaImp,finalBodyMacro,macroNorm] at h
  have hl := congrArg (fun z=>F (G z)) h
  have hr := congrArg (fun z=>G (G z)) h
  simp only [sndPair,fstPair] at hl hr
  constructor
  · unfold finalLeftPR at1
    rw [impLeftEval,sndPair]
    change at2 logicalAlphaRawPR (F (G (G (at1 finalFormPR n)))) o=_
    rw [raw,sndPair,fstPair];exact hl
  · unfold finalRightPR at1
    rw [impRightEval,sndPair]
    change at2 logicalAlphaRawPR (G (G (G (at1 finalFormPR n)))) o=_
    rw [raw,sndPair,sndPair];exact hr

#print axioms finalPartsNorm
end OrdinalAnalysis.PAReflection.Source
