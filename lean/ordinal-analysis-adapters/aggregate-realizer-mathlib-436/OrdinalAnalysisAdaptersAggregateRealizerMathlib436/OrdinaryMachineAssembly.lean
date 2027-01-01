import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.UniformOrdinaryClockCompiler
import Mathlib.Computability.PartrecCode

/-! Primitive-recursive assembly of the exact ordinary history-label
machine from its finite generated code components. This is not a claim
that the upstream terminating searches are primitive recursive. -/
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk Aperture.Code Aperture.ComputabilityBridge.ExplicitCode
open Nat.Partrec.Code

def runtimeOpenCode (c : RCode) : RCode :=
  applicationWitness (.comp c (.const openWitnessInput)) .id

theorem runtimeOpenCodePrimrec : Primrec runtimeOpenCode := by
  unfold runtimeOpenCode applicationWitness
  exact primrec₂_comp.comp (Primrec.const _) (primrec₂_pair.comp
    (primrec₂_comp.comp Primrec.id (Primrec.const _)) (Primrec.const _))

def assembleZeroCode (p : RCode × RCode) : RCode :=
  .comp p.2 (.pair .id (.comp (.rfind' p.1) (.pair .id .zero)))

theorem assembleZeroCodePrimrec : Primrec assembleZeroCode := by
  unfold assembleZeroCode
  exact primrec₂_comp.comp Primrec.snd (primrec₂_pair.comp (Primrec.const _)
    (primrec₂_comp.comp (primrec_rfind'.comp Primrec.fst) (Primrec.const _)))

def assembleOrdinaryCode (p : RCode × RCode × RCode) : RCode :=
  .comp p.2.2 (.comp (unaryMachine oddShiftPR)
    (.comp p.2.1 (.comp (unaryMachine receiptAddressPR) p.1)))

theorem assembleOrdinaryCodePrimrec : Primrec assembleOrdinaryCode := by
  unfold assembleOrdinaryCode
  exact primrec₂_comp.comp (Primrec.snd.comp Primrec.snd)
    (primrec₂_comp.comp (Primrec.const _) (primrec₂_comp.comp
      (Primrec.fst.comp Primrec.snd) (primrec₂_comp.comp (Primrec.const _) Primrec.fst)))

def assembleGeneratedCode (p : RCode × RCode × RCode × RCode) : RCode :=
  assembleOrdinaryCode (p.1, runtimeOpenCode p.2.1, assembleZeroCode (p.2.2.1,p.2.2.2))

theorem assembleGeneratedCodePrimrec : Primrec assembleGeneratedCode := by
  unfold assembleGeneratedCode
  exact assembleOrdinaryCodePrimrec.comp (Primrec.fst.pair
    ((runtimeOpenCodePrimrec.comp (Primrec.fst.comp Primrec.snd)).pair
      (assembleZeroCodePrimrec.comp (Primrec.snd.comp Primrec.snd))))

theorem assembleZeroCodeExact (g b : Nat) :
    assembleZeroCode (binaryMachine (stageGatePR g b), binaryMachine (stageNodePR b)) =
      zeroNodeMachine g b := rfl

theorem assembleOrdinaryCodeExact (g : Nat) (out : ClockCompiledOutput) (op : OpenCompiledOutput) :
    assembleOrdinaryCode (out.machine,op.machine,zeroNodeMachine g op.stage) =
      (composeClockWithOpen g out op).machine := rfl

#print axioms runtimeOpenCodePrimrec
#print axioms assembleGeneratedCodePrimrec
#print axioms assembleOrdinaryCodeExact
end NativeLongAsk.OrderSemantic.OpenAggregate
