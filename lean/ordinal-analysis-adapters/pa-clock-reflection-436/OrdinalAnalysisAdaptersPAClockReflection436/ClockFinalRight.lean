import OrdinalAnalysisAdaptersPAClockReflection436.ClockHaltLiteralNorm
import OrdinalAnalysisAdaptersPAClockReflection436.ClockMacroFinalParts

/-! Exact final arithmetic halting formula comparison.  The target is the
original unshifted PA reflection body, not an independently chosen
arithmetically equivalent formula. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace OrdinalAnalysis.PAReflection.Source
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Schematic.Numeric
open L2Logic.PredicateMacro
open Aperture.PRA.LiteralDiagonal.Model.Final
open OrdinalAnalysis.PAReflection.Reverse
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type} [Ops M] [Model M]

def haltLiteral : PAForm := .ex 1 graphTemplateB

theorem haltLiteralRaw (n:M) :
    G (at1 haltCodePR n)=at2 formSubPR (lit (formCode haltLiteral)) (pairN (lit 2) (numTerm n)) := by
  unfold haltCodePR haltCode at1 mkEx
  simp only [mkNeg,mkAll,canonFE,PALogic.Spec.PA.Certificate.NumericalCheck.neg,taggedModel,all,binModel,rawModel,sndPair,constE,oneE,Equations.proj]
  unfold haltLiteral PALogic.Spec.PA.Form.ex
  rw [formCode,literalPair,formCode,literalPair,literalPair,formCode,literalPair,subNeg,subAll,ite_eq_right (fun h=>by have e:=litInjective 2 1 h;contradiction),subNeg]
  apply congrArg (fun z=>pairN (lit 4) (pairN (lit 5) (pairN (lit 1) (pairN (lit 4) z))))
  change G (at1 bodyProgramB n)=_
  unfold bodyProgramB bodyRawProgramB at1
  simp only [canonFE,sndPair,twoE,pairE,constE,oneE,Equations.proj]
  rfl

theorem graphSizeHalt:
    schemaSize (dummyRaw:M) (L2Logic.L2.ofPA graphTemplateB)=
      schemaSize (Z:M) (graphPattern haltPredTwo) := by
  exact schemaGraphSize dummyRaw Z haltPredTwo graphArgs _ (.num 1) _

theorem haltLiteralMacro (n o s:M)(P:M→M):
    schemaNormEnv (dummyRaw:M) o (L2Logic.L2.ofPA haltLiteral) (envSet literalEnv 2 (numTerm n))=
      macroNorm P s o halt (fun _=>numTerm n) := by
  let y:=o⊕ₚS (S (schemaSize (Z:M) (graphPattern haltPredTwo)))
  unfold haltLiteral PALogic.Spec.PA.Form.ex halt
  simp only [L2Logic.L2.ofPA,schemaNormEnv,schemaSize,macroNorm,macroSize,graphSizeHalt]
  change pairN (lit 4) (pairN (lit 5) (pairN y (pairN (lit 4)
    (schemaNormEnv dummyRaw o (L2Logic.L2.ofPA graphTemplateB)
      (envSet (envSet literalEnv 2 (numTerm n)) 1 (pairN Z y))))))=_
  apply congrArg (fun z=>pairN (lit 4) (pairN (lit 5) (pairN y (pairN (lit 4) z))))
  let E:=envSet (envSet literalEnv 2 (numTerm n)) 1 (pairN Z y)
  change schemaNormEnv dummyRaw o (L2Logic.ACA0.Context.graph haltPredTwo graphArgs (.num 1)) E=_
  rw [schemaGraphPattern]
  apply Eq.trans (schemaNormPAIndep dummyRaw Z o _ _)
  apply congrArg (schemaNormEnv Z o (graphPattern haltPredTwo))
  congr 1
  funext i
  refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>k.elim0) j) i
  · simp only [graphArgs,Fin.cases_zero,PALogic.Schematic.Numeric.termEnv,E,envSet,show (2:Nat)≠1 by decide,ite_false,ite_true]
    rfl
  · change termEnv E (.var 1)=_
    simp only [PALogic.Schematic.Numeric.termEnv,E,envSet,ite_true]
    rfl

theorem haltCodeNorm (n o:M)(h0:(lit (formCode haltLiteral):M)<ₚo)(hx:(lit 2:M)<ₚo):
    at2 logicalAlphaRawPR (G (at1 haltCodePR n)) o=
      macroNorm (macroPred (predNorm o (dummyM n))) (at1 logicalSizePR (predNorm o (dummyM n))) o halt (fun _=>numTerm n) := by
  rw [haltLiteralRaw,literalFormNumeralNorm o n 2 haltLiteral hx h0,haltLiteralMacro]

theorem finalRightNormEq (n o:M)(ha:G (dummyM n)<ₚo)(ht:macroAllM finalBodyMacro (dummyM n)<ₚo)
    (hh:(lit (formCode haltLiteral):M)<ₚo)(hx:(lit 2:M)<ₚo):
    at2 logicalAlphaRawPR (G (at1 finalRightPR n)) o=
      at2 logicalAlphaRawPR (G (at1 haltCodePR n)) o := by
  rw [(finalPartsNorm n o ha ht).2,haltCodeNorm n o hh hx]
  rfl

#print axioms finalRightNormEq
end OrdinalAnalysis.PAReflection.Source
